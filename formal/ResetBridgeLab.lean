import ResetBridgeBench

/-!
# Recursive laboratory experiments on actual gates

The broad laboratory permits arbitrary finite instruments, arbitrary
positive prefix effects and private output registers. The qubit
laboratory uses isometries acting on the specified states. A fresh
output is compressed with the isolated archive, if present, before
the next boundary.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gram

variable {ι : Type} [Fintype ι] {G H : Gram} {P : ι → Gram}

def QubitStep (G : Gram) (P : ι → Gram) : Prop :=
  ∃ A : ι → Mat Bool, (∑ i, (A i)ᴴ * A i) = 1 ∧
    ∀ i s, act (A i) (G.state s) = (P i).state s

theorem QubitStep.operation (h : G.QubitStep P) : G.Operation P := by
  obtain ⟨A,ha,he⟩ := h
  refine ⟨Bool,Bool,inferInstance,inferInstance,inferInstance,G.state,A,G.code.pair_eq,ha,?_⟩
  intro i
  simp only [he]
  exact (P i).code.pair_eq

def carried (G : Gram) (a : Bool) : Bool → Ket Bool :=
  if a then G.state else labels (qubit (Real.sqrt G.a) 0) (qubit (Real.sqrt G.b) 0)

theorem kept (G : Gram) (a : Bool) : (G.keep a).Realizes (G.carried a) := by
  cases a
  · exact G.erase_common
  · exact G.code

def Recode (a : Bool) (G H : Gram) : Prop :=
  Simulates (fun s => tensorKet (G.carried a s) (H.state s)) ((G.keep a).schur H).state

theorem recode (a : Bool) (G H : Gram) : Recode a G H := by
  apply simulate
  rw [show ∀ K : Gram, record K.state = K from fun K => K.code.pair_eq,
    show record (fun s => tensorKet (G.carried a s) (H.state s)) =
      (G.keep a).schur H from ((G.kept a).schur H.code).pair_eq]
  exact .refl _

theorem terminal_step (G : Gram) :
    ∃ P : Bool → Gram, G.QubitStep P ∧ G.score 1 = payoff P := by
  obtain ⟨P,Q,h,_,_,he,_⟩ := G.balanced
  exact ⟨_,h.bool.instrument,he.symm⟩

end Gram

inductive Setup where
  | done
  | node (b : Bench) (next : Fin b.L → Setup)

namespace Setup

def tree : Setup → Tree
  | .done => .done
  | .node b next => .node b.menu (fun i => (next i).tree)

def general (a d : Bool) : Setup → Reward
  | .done => fun G v => ∃ P : Bool → Gram, G.Operation P ∧ v = Gram.payoff P
  | .node b next => fun G v =>
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Gram) (B : ι → Fin b.L → Gram)
      (w : ι → Fin b.L → ℝ), G.Operation P ∧ (∀ i, b.Positive d (B i)) ∧
      (∀ i j, (next j).general a d (((P i).keep a).schur (B i j)) (w i j)) ∧
      v = ∑ i, ∑ j, w i j

def qubits (a d : Bool) : Setup → Reward
  | .done => fun G v => ∃ P : Bool → Gram, G.QubitStep P ∧ v = Gram.payoff P
  | .node b next => fun G v =>
    ∃ (P : Fin 3 → Gram) (B : Fin 3 → Fin b.L → Gram) (w : Fin 3 → Fin b.L → ℝ),
      G.QubitStep P ∧ (∀ i, b.Causal d (B i)) ∧
      (∀ i j, Gram.Recode a (P i) (B i j)) ∧
      (∀ i j, (next j).qubits a d (((P i).keep a).schur (B i j)) (w i j)) ∧
      v = ∑ i, ∑ j, w i j

variable {a d : Bool} {S : Setup} {G : Gram} {v : ℝ}

theorem qubits_general (h : S.qubits a d G v) : S.general a d G v := by
  induction S generalizing G v with
  | done =>
    obtain ⟨P,hP,rfl⟩ := h
    exact ⟨P,hP.operation,rfl⟩
  | node b next ih =>
    obtain ⟨P,B,w,hP,hB,_,hw,rfl⟩ := h
    exact ⟨Fin 3,inferInstance,P,B,w,hP.operation,fun i => (hB i).positive,
      fun i j => ih j (hw i j),rfl⟩

theorem general_bound (h : S.general a d G v) : v ≤ S.tree.value a d G := by
  induction S generalizing G v with
  | done =>
    obtain ⟨P,hP,rfl⟩ := h
    rw [tree,Tree.terminal]
    exact hP.relaxed.payoff_le
  | node b next ih =>
    obtain ⟨ι,_,P,B,w,hP,hB,hw,rfl⟩ := h
    choose p hp hr using fun i => (hB i).reduce
    rw [tree]
    refine le_trans ?_ (Tree.arbitrary (p := p) hP.relaxed hp)
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (ih j (hw i j)).trans ((next j).tree.better a d
        ((Gram.Covers.refl _).schur (hr i j)))

theorem qubits_realize (S : Setup) (a d : Bool) (G : Gram) :
    S.qubits a d G (S.tree.value a d G) := by
  induction S generalizing G with
  | done =>
    rw [tree,Tree.terminal]
    exact G.terminal_step
  | node b next ih =>
    obtain ⟨P,p,hP,hp,he⟩ := Tree.recursion b.menu (fun j => (next j).tree) a d G
    exact ⟨P,fun i => (p i).stop,_,hP.instrument,
      fun i => Bench.causal (b := b) (hp i),fun _ _ => Gram.recode _ _ _,
      fun _ j => ih j _,he⟩

theorem optimal (S : Setup) (a d : Bool) (G : Gram) :
    IsGreatest {v | S.general a d G v} (S.tree.value a d G) ∧
    IsGreatest {v | S.qubits a d G v} (S.tree.value a d G) :=
  ⟨⟨qubits_general (S.qubits_realize _ _ _),fun _ h => general_bound h⟩,
    ⟨S.qubits_realize _ _ _,fun _ h => general_bound (qubits_general h)⟩⟩

theorem optimal_declared (S : Setup) (a : Bool) :
    IsGreatest {v | S.general a true Tree.prior v} (Real.sqrt (1-S.tree.overlap^2)) ∧
    IsGreatest {v | S.qubits a true Tree.prior v} (Real.sqrt (1-S.tree.overlap^2)) := by
  rw [← Tree.declared_contrast _ a]
  exact S.optimal _ _ _

end Setup

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Setup.general_bound
#print axioms QuantumLearning.GatePair.Setup.qubits_realize
#print axioms QuantumLearning.GatePair.Setup.optimal
#print axioms QuantumLearning.GatePair.Setup.optimal_declared
