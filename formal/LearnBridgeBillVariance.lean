import LearnBridgeBillExpected

/-!
# Absorbing all inverse-variance charges into the scan and inverse square scales
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Billing
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}

theorem mass (hp : Moment P s) (hs : 0 < s) (ℓ : ℕ) :
    ∑ a : Project.Index ℓ, (Project.height s ℓ + P.both a.val) ≤
      (2+32*M)/dyad ℓ (Bands.order s) := by
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div]
  refine add_le_add ?_ (Project.trace hp hs ℓ)
  have hb := size_pos ℓ
  by_cases h : 1 < s
  · rw [Project.height,ite_eq_left h,Bands.order,min_eq_right h.le,dyad_one]
    refine (mul_le_mul_of_nonneg_right (Gate.count_le _)
      (by positivity : 0 ≤ 1/size ℓ^2)).trans_eq ?_
    field_simp
  have := dyad_pos ℓ (Bands.order s)
  rw [Project.height,ite_eq_right h,mul_zero]
  positivity

theorem small_share (hd : Cover s δ J) (ℓ : ℕ) :
    (1/dyad ℓ (Bands.order s))/Project.quota s δ J ℓ ^2 ≤ 1/δ^2 * decay s ℓ := by
  have hδ := hd.accuracy
  have hp := order_pos hd.positive
  have ha := dyad_pos ℓ (Bands.order s)
  have hb := dyad_pos ℓ (Bands.order s/4)
  have ht : δ / dyad ℓ (Bands.order s / 4) ≤ Project.quota s δ J ℓ := le_max_left _ _
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) ht 2)).trans ?_
  have hh := dyad_exp ℓ (by push_cast; linarith :
    (↑(2:ℕ):ℝ) * (Bands.order s / 4) + Bands.order s / 4 ≤ Bands.order s)
  rw [dyad_add,← dyad_pow] at hh
  rw [decay]
  field_simp
  exact hh

theorem bulk (B : BinaryDevice) (hd : Cover s δ J) (N ℓ : ℕ) :
    let t := Project.quota s δ J ℓ
    Fintype.card (Project.Index ℓ) * (1/t + B.ρ/t^2) ≤
      2 * Gate.interim B s δ J N ℓ := by
  have ht := Project.quota_pos s hd.accuracy J ℓ
  have hv := Gate.surplus_nn s ht ℓ
  have hz := size_pos ℓ
  have hρ := B.rho_nonneg
  have hg := (search_size ℓ).le
  have hu := startup_pos B ht hg N
  dsimp only
  refine (mul_le_mul (Gate.count_le ℓ) (startup_fog B ht hg N)
    (by positivity) (by positivity)).trans ?_
  rw [Gate.interim,mul_assoc,mul_comm (size ℓ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) hu.le) zero_le_two

#print axioms mass
#print axioms small_share
#print axioms bulk

end Billing
end Dark
end QuantumLearning.Stationary
