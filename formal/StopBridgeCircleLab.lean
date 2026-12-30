import StopBridgePulseCost

/-!
# Finite phase experiments with a fixed multiset

Every boundary may use an instrument on all isolated outputs. Its
classical result can select both the next prefix and the known phase
correction. An experiment in declared mode has only one endpoint in
each fresh packet, after the boundary decisions have been made.
-/

open Matrix Phase Phase.Metrology Finset Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle
open WordFamily StopTail StopHull Prices

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Real
variable {G : Grid n} {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

variable {B : Multiset ℕ} {flex : Bool}
  {α : Type} [Fintype α] [DecidableEq α] {X : ℝ → Mat α}


inductive Lab (flex : Bool) (Ω : Type) [Fintype Ω] :
    Multiset ℕ → {α : Type} → [Fintype α] → [DecidableEq α] →
    (ℝ → Mat α) → (Ω → ℝ → ℝ) → Prop
  | finish {α : Type} [Fintype α] [DecidableEq α] (X : ℝ → Mat α) {H : Ω → Mat α}
      (hh : POVM H) :
      Lab flex Ω 0 X (fun y x => rp (H y) (X x))
  | process {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
      {γ : ι → Type} [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
      {C : ∀ i, Operation α (γ i)} {B : Multiset ℕ} {X : ℝ → Mat α}
      {Q : ι → Ω → ℝ → ℝ} (hc : Complete C)
      (next : ∀ i, Lab flex Ω B ((C i).push ∘ X) (Q i)) :
      Lab flex Ω B X (marginal Q)
  | step {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} {G : Grid n}
      {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
      {B : Multiset ℕ} {X : ℝ → Mat α} {Q : Fin n → Ω → ℝ → ℝ}
      (p : Packet G β) (ha : Allowed flex B G)
      (next : ∀ i, Lab flex Ω (B.erase (duration G i)) (fun x => X x ⊗ₖ p.out i x) (Q i)) :
      Lab flex Ω B X (marginal Q)

def Performs (flex : Bool) (B : Multiset ℕ) (P : Ω → ℝ → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
    X.PosSemidef ∧ X.trace = 1 ∧ Lab flex Ω B (fun _ => X) P

theorem Lab.periodic (h : Lab flex Ω B X P) (hx : Function.Periodic X (2*π)) :
    ∀ y, Function.Periodic (P y) (2*π) := by
  induction h with
  | finish _ hh => exact fun y => hx.comp (rp _)
  | @process α ι _ _ _ γ _ _ C B X Q hc _ ih =>
    intro y x
    exact sum_congr rfl fun i _ => ih i (hx.comp (C i).push) y x
  | @step α _ _ n G β _ _ B X Q p ha _ ih =>
    intro y x
    refine sum_congr rfl fun i _ => ih i ?_ y x
    intro t
    dsimp only
    rw [hx t,p.periodic i t]

theorem Performs.periodic (h : Performs flex B P) : ∀ y, Function.Periodic (P y) (2*π) := by
  obtain ⟨_,_,_,_,_,_,hh⟩ := h
  exact hh.periodic (fun _ => rfl)

def atPhase (X : ℝ → Mat α) (θ t : ℝ) := X (θ+t)

structure Score (θ : ℝ) (X : ℝ → Mat α) (P : Ω → ℝ → ℝ) (J : ℝ) : Prop where
  smooth : Smooth (shift P θ)
  total : ∀ t, ∑ y, shift P θ y t = mass (atPhase X θ) t
  bound : StopFilter.information (shift P θ) ≤ qfi (atPhase X θ) + mass (atPhase X θ) 0 * J

#print axioms Lab.periodic
#print axioms Performs.periodic
end QuantumLearning.StopBridge.Circle
