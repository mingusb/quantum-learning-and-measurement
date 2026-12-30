import LearnBridgeDarkScreen

/-!
# A larger accuracy scale for a mode with a strong residual
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

def enlarged (t D u : ℝ) := √(4*t*u/D)

theorem Budget.leakage (hb : Budget B h t R D k) : R*h ≤ k*B.κ*t^2 := by
  rcases hb.baseline.eq_or_lt with hh | hh
  · rw [← hh,mul_zero]
    have := B.contrast
    positivity
  linarith [hb.leak hh,mul_pos hb.rate_pos hb.accuracy]

theorem Budget.enlarge (hb : Budget B h t R D k) (hu : t ≤ u) (hq : q ≤ h+u) :
    0 < enlarged t D u ∧ 1 ≤ k*B.κ*enlarged t D u ∧
      B.ρ+q ≤ k*B.κ*(enlarged t D u)^2 := by
  have ht := hb.accuracy
  have hu' := ht.trans_le hu
  have hd := zero_lt_one.trans_le hb.unit
  have hκ := B.contrast
  have hn : 0 ≤ k*B.κ := by positivity
  have he : (enlarged t D u)^2 = 4*t*u/D := Real.sq_sqrt (by positivity)
  refine ⟨by unfold enlarged; positivity,?_,?_⟩
  · have hs : t/D ≤ enlarged t D u := by
      apply le_of_sq_le_sq _ (by unfold enlarged; positivity)
      rw [he]
      field_simp
      linarith [mul_le_mul_of_nonneg_left hb.unit hu'.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hn)
    rw [← mul_div_assoc]
    exact (one_le_div hd).mpr hb.linear
  have h₀ : D*B.ρ ≤ k*B.κ*t*u := by
    refine (mul_le_mul_of_nonneg_right hb.order B.rho_nonneg).trans (hb.noise.trans ?_)
    rw [sq,← mul_assoc]
    gcongr
  have h₁ : D*h ≤ k*B.κ*t*u := by
    refine (mul_le_mul_of_nonneg_right hb.order hb.baseline).trans (hb.leakage.trans ?_)
    rw [sq,← mul_assoc]
    gcongr
  rw [he,← mul_div_assoc]
  apply (le_div_iff₀ hd).mpr
  linarith [mul_le_mul_of_nonneg_right hb.linear hu'.le,mul_le_mul_of_nonneg_left hq hd.le,
    mul_nonneg (mul_nonneg hn ht.le) hu'.le]

#print axioms Budget.enlarge

end Dark
end QuantumLearning.Stationary
