import ResetBridgePurification

/-!
# Fresh tests and causal implementations in the same physical menu

The gate pair at each use may act in its own dimension. A declared
ending must be enforced as an operator constraint, including for inputs
outside the two hypotheses.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


structure Bench where
  L : ℕ
  n : Fin L → Type
  fin : ∀ i, Fintype (n i)
  dec : ∀ i, DecidableEq (n i)
  nonempty : ∀ i, Nonempty (n i)
  gates : ∀ i, @Gate (n i) (fin i) (dec i)
  allowed : Fin L → Prop
  available : ∃ j, allowed j

attribute [instance] Bench.fin Bench.dec Bench.nonempty

namespace Bench

def menu (b : Bench) : Menu := ⟨b.L,angles b.gates,b.allowed,b.available⟩

def Scope (b : Bench) (d : Bool) (S : Fin b.L → Prop) : Prop :=
  (∀ i, S i → b.allowed i) ∧
  (d = true → ∃ i, S i ∧ ∀ j, S j → j = i)

def Positive (b : Bench) (d : Bool) (B : Fin b.L → Gram) : Prop :=
  ∃ S : Fin b.L → Prop, b.Scope d S ∧ ∃ T : ∀ t, Mat (Prefix b.n t), Test S T ∧
    ∀ i, Implements (signal b.gates (Finset.Iic i)) (B i) (T i)

def Causal (b : Bench) (d : Bool) (B : Fin b.L → Gram) : Prop :=
  ∃ S : Fin b.L → Prop, b.Scope d S ∧ ∃ p : Plan (angles b.gates) S,
    Nonempty (Circuit b.gates p) ∧ p.stop = B

variable {b : Bench} {d : Bool} {B : Fin b.L → Gram} {S : Fin b.L → Prop}

theorem Causal.positive (h : b.Causal d B) : b.Positive d B := by
  obtain ⟨S,hS,p,_,rfl⟩ := h
  exact ⟨S,hS,p.tester⟩

theorem Positive.reduce (h : b.Positive d B) :
    ∃ p : b.menu.Path, Restrict d b.allowed p.stop ∧ ∀ i, (p.stop i).Covers (B i) := by
  obtain ⟨S,hS,T,ht,hB⟩ := h
  obtain ⟨p,hp⟩ := ht.simulated (B := fun i => CFC.sqrt (T i))
    (fun i => sqrt_effect (ht.positive i)) b.gates
  let q : b.menu.Path := ⟨p.live,p.stop,p.first,p.last,p.split,fun i hi =>
    p.forbidden i (fun h => hi (hS.1 i h))⟩
  refine ⟨q,?_,?_⟩
  · intro hd
    obtain ⟨j,hj,h⟩ := hS.2 hd
    exact ⟨j,hS.1 j hj,fun i hi => p.forbidden i (fun hu => hi (h i hu))⟩
  · intro i
    exact (hp i).trans ((hB i).covers (sqrt_effect (ht.positive i)))

theorem causal {p : b.menu.Path} (h : Restrict d b.allowed p.stop) :
    b.Causal d p.stop := by
  by_cases hd : d = true
  · obtain ⟨j,hj,hp⟩ := h hd
    let S := fun i => i = j
    let q : Plan (angles b.gates) S := ⟨p.live,p.stop,p.first,p.last,p.split,hp⟩
    exact ⟨S,⟨fun i hi => (show i = j from hi).symm ▸ hj,
      fun _ => ⟨j,rfl,fun _ hi => hi⟩⟩,q,q.realizable,rfl⟩
  exact ⟨b.allowed,⟨fun _ hi => hi,fun he => (hd he).elim⟩,p,Plan.realizable (U := b.gates) (allowed := b.allowed) p,rfl⟩

theorem Positive.causal (h : b.Positive d B) :
    ∃ A, b.Causal d A ∧ ∀ i, (A i).Covers (B i) := by
  obtain ⟨p,hp,hb⟩ := h.reduce
  exact ⟨p.stop,Bench.causal (b := b) hp,hb⟩

theorem positive_output {T : ∀ t, Mat (Prefix b.n t)} (hs : b.Scope d S) (ht : Test S T)
    {m : Fin b.L → Type} [∀ t, Fintype (m t)]
    (A : ∀ t, Matrix (m t) (Prefix b.n t) ℂ) (ha : ∀ t, (A t)ᴴ * A t = T t) :
    b.Positive d (fun i => record (fun s => output A (fun k => (b.gates k).select s) i)) := by
  refine ⟨S,hs,T,ht,fun i => ?_⟩
  apply Simulates.implements (ht.positive i)
  apply simulate
  rw [show ∀ G : Gram, record G.state = G from fun G => G.code.pair_eq]
  rw [record_eq_of_effect (signal b.gates (Finset.Iic i)) (B := A i)
    ((sqrt_effect (ht.positive i)).trans (ha i).symm)]
  exact Gram.Covers.refl _

theorem positive_kraus {T : ∀ t, Mat (Prefix b.n t)} (hs : b.Scope d S) (ht : Test S T)
    {m r : Fin b.L → Type} [∀ t, Fintype (m t)] [∀ t, Fintype (r t)]
    (A : ∀ t, r t → Matrix (m t) (Prefix b.n t) ℂ)
    (ha : ∀ t, ∑ k, (A t k)ᴴ * A t k = T t) :
    b.Positive d (fun i => record (fun s =>
      output (fun t => stack (A t)) (fun k => (b.gates k).select s) i)) :=
  positive_output hs ht _ (fun i => (stack_gram _).trans (ha i))

end Bench

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Bench.Positive.reduce
#print axioms QuantumLearning.GatePair.Bench.causal
#print axioms QuantumLearning.GatePair.Bench.Positive.causal
#print axioms QuantumLearning.GatePair.Bench.positive_kraus
