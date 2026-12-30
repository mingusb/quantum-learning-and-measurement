import PaperAuditFifthChoice
import WordBinaryNetwork

/-!
# A physical one-fifth guarantee in every order and in parallel
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open CombFactor WordFamily
open scoped Matrix

variable {ι : Type} {P : ι → List Port}
  {X Y Z : ∀ i, Sq (P i) ℂ} {u : ℂ} {T : ℝ}

def PhysicalFifth (P : ι → List Port) (X Y : ∀ i, Sq (P i) ℂ) (T : ℝ) : Prop :=
  ∃ (a b : ∀ i, Arm (P i)) (u : ℂ), u * conj u = 1 ∧
    (∀ (m : ℕ) (hm : 1 ≤ m) (t : Fin m), axes hm u t * conj (axes hm u t) = 1) ∧
    ∀ (m : ℕ) (e : Fin m ≃ ι) (c₀ c₁ : ∀ i, Circuit (P i)) (z₀ z₁ : ι → ℂ),
      realizes P X c₀ z₀ → realizes P Y c₁ z₁ →
        T / 5 ≤ sequential e a b c₁ z₁ u - sequential e a b c₀ z₀ u ∧
        T / 5 ≤ parallel e a b c₁ z₁ u - parallel e a b c₀ z₀ u

variable [DecidableEq ι]

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- Binary discrimination with a choice of sequence, including adaptive competitors. -/
theorem network_fifth (slots : Ω → Finset ι)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hx : ∀ i, proc (portSpace (P i)) (X i)) (hy : ∀ i, proc (portSpace (P i)) (Y i)) :
    ∃ w : Ω, PhysicalFifth (fun i : slots w => P i) (onWord (slots w) X) (onWord (slots w) Y)
        (familyT slots (spaces P) X Y) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) X) c z) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) Y) c z) := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨w, Z, u, H, K, h⟩ := family_fifth (S := spaces P) (X := X) (Y := Y) slots
    (fun i => portSpace_traceless _) hx hy
  have hc : Certificate (spaces (fun i : slots w => P i)) (onWord (slots w) X)
      (onWord (slots w) Y) (6 * (familyT slots (spaces P) X Y / 5)) Z u H K := h
  have hp := hc.physical (fun i => ha i) (fun i => ho i)
  unfold Physical at hp
  simp only [mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)] at hp
  exact ⟨w, hp,
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hx i),
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hy i)⟩

#print axioms network_fifth
end QuantumLearning.Fifth
