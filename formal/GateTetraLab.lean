import GateTetraLive

/-!
# Translation from the physical laboratory to a single positive tester
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

variable {L M : Type} [Fintype L] [Fintype M]

def active {A B : Type} [Fintype A] (K : Matrix B A ℂ)
    (ρ : RegisterLaw n A) : RegisterLaw n B := fun b => K * ρ b * Kᴴ

def received (i : Fin n) (k : Bool) (ρ : RegisterLaw n (D × L)) :
    RegisterLaw n (D × L) := fun b => onRegister (b i k) (ρ b)

def collectPaths {R : Type} [Fintype R] (p : R → Report n) : Report n :=
  fun b j => ∑ r, p r b j

/-- Outcomes are obtained by the usual unnormalized state propagation.
A classical signal selects the continuation. The process may stop at any node. -/
inductive Lab (n : ℕ) : {A : Type} → [Fintype A] → Stage (n:=n) →
    RegisterLaw n A → Report n → Prop where
  | finish {A : Type} [Fintype A] (g : Answers n) {s : Stage (n:=n)}
      (ρ : RegisterLaw n A) : Lab n s ρ (say g ρ)
  | operate {A B R : Type} [Fintype A] [Fintype B] [Fintype R] [DecidableEq A]
      {s : Stage (n:=n)} {ρ : RegisterLaw n A}
      (K : R → Matrix B A ℂ) (hk : ∑ r, (K r)ᴴ*K r = 1) (p : R → Report n)
      (continuations : ∀ r, Lab n s (active (K r) ρ) (p r)) :
      Lab n s ρ (collectPaths p)
  | query {A : Type} [Fintype A] {s : Stage (n:=n)}
      {ρ : RegisterLaw n (D × A)} {p : Report n}
      (i : Fin n) (k : Bool) (hi : s i = beforeCall k)
      (continuation : Lab n (Function.update s i (afterCall k)) (received i k ρ) p) :
      Lab n s ρ p

theorem lab_rule {s : Stage (n:=n)} {p : Report n} {ρ : RegisterLaw n L}
    (tree : Lab n s ρ p) (W : Matrix L (ListSpace n) ℂ)
    (e : ∀ b, ρ b = bulk b s W) : implementsBranch s W p := by
  induction tree with
  | finish g ρ =>
    rw [show ρ = _ from funext e]
    exact can_stop _ _ _
  | @operate A B R _ _ _ _ s ρ K hk p _ ih =>
    have branches (r : R) := ih r (K r * W) (fun b => by rw [at_control,← e]; rfl)
    unfold implementsBranch at branches
    choose E he hq using branches
    refine ⟨accumulated E, .operate K hk E he,fun b hb j => ?_⟩
    simp only [accumulated,Matrix.sum_mul,Matrix.trace_sum,collectPaths]
    exact Finset.sum_congr rfl fun r _ => hq r b hb j
  | query i k hi _ ih =>
    obtain ⟨E,he,hp⟩ := ih (connect i k W) (fun b => by rw [slot_run b hi,← e]; rfl)
    exact ⟨E,.query i k hi he,hp⟩

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.lab_rule

