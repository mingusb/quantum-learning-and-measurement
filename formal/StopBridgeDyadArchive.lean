import StopBridgeDyadAdvance

/-!
# Identical fresh processes with a classical stopping record

At a boundary a complete instrument may inspect the full quantum archive.
Each branch then picks a fresh prefix experiment. Its duration and any other
labels are classical. Its quantum output joins the old archive only on exit.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}

open QuantumLearning.Reset.Precision
variable [DecidableEq A] [Nonempty A] {V : Submodule ℝ (Mat A)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}

open Declared
variable [DecidableEq B] {X : E → Mat B} {P : Ω → E → ℝ}
    {F : Set (List ℕ)} {l₀ : List ℕ} {z : ℝ}

inductive Stopped (V : Submodule ℝ (Mat A)) (f : E → Mat A) (Ω : Type) [Fintype Ω] :
    Set (List ℕ) → {α : Type} → [Fintype α] → [DecidableEq α] →
    (E → Mat α) → (Ω → E → ℝ) → Prop
  | measure {α : Type} [Fintype α] [DecidableEq α] {F : Set (List ℕ)}
      (X : E → Mat α) {H : Ω → Mat α} (hl : [] ∈ F) (hh : POVM H) :
      Stopped V f Ω F X (fun y x => rp (H y) (X x))
  | process {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
      {β : ι → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
      {C : ∀ i, Operation α (β i)} {F : Set (List ℕ)} {X : E → Mat α}
      {P : ι → Ω → E → ℝ} (hc : Complete C)
      (next : ∀ i, Stopped V f Ω F ((C i).push ∘ X) (P i)) :
      Stopped V f Ω F X (marginal P)
  | step {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
      {β : ι → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
      {depth : ι → ℕ} {C : ∀ i, Operation (Fin (depth i) → A) (β i)}
      {F : Set (List ℕ)} {X : E → Mat α} {P : ι → Ω → E → ℝ}
      (hc : Valid V depth C) (hl : ∀ i, (after F (depth i)).Nonempty)
      (next : ∀ i, Stopped V f Ω (after F (depth i))
        (fun x => X x ⊗ₖ output depth C f i x) (P i)) :
      Stopped V f Ω F X (marginal P)

def Feasible (V : Submodule ℝ (Mat A)) (f : E → Mat A) (F : Set (List ℕ))
    (P : Ω → E → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
    X.PosSemidef ∧ X.trace = 1 ∧ Stopped V f Ω F (fun _ => X) P

omit [Nonempty A] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Stopped.preset {α : Type} [Fintype α] [DecidableEq α] {Y : E → Mat α}
    (hy : blocks V f n α Y) (hl : (after F n).Nonempty)
    (hn : Stopped V f Ω (after F n) (fun x => X x ⊗ₖ Y x) P) :
    Stopped V f Ω F X P := by
  obtain ⟨C,hc,rfl⟩ := hy
  have ht : Valid V (fun _ : Unit => n) (β := fun _ => α) (fun _ => C) := by
    intro Y hw
    have he := hc (fun i => Y i) (fun i => hw i)
    rw [Operation.pairing,one_mul] at he
    rw [Fintype.sum_unique]
    exact he
  have he := Stopped.step (X := X) (P := fun _ => P) ht (fun _ => hl) (fun _ => hn)
  convert he using 1
  funext y x
  simp only [marginal,Fintype.sum_unique]

#print axioms Stopped.preset
end QuantumLearning.StopBridge.Dyadic
