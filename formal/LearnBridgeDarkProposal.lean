import LearnBridgeDarkPrices

/-!
# Verification of all the screening budget inequalities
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

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

theorem request_parts (B : BinaryDevice) (ht : 0 < t) (hh : 0 ≤ h) (hD : 1 ≤ D)
    (hR : D ≤ R) (hk : request B t h R D ≤ k * B.κ) :
    D/t ≤ k*B.κ ∧ R*(fog t B.ρ/t) ≤ k*B.κ ∧ R * surcharge t h ≤ k*B.κ := by
  have := fog_nonneg ht B.rho_nonneg
  have := surcharge_nonneg ht hh
  have := zero_lt_one.trans_le hD
  have := zero_lt_one.trans_le (hD.trans hR)
  rw [request,mul_add] at hk
  exact ⟨le_trans (le_add_of_nonneg_right (by positivity)) hk,
    le_trans (le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_right (by positivity))) hk,
    le_trans (le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (by positivity))) hk⟩

theorem rateLog_mono (ht : 0 < t) (hρ : 0 ≤ q) (hu : t ≤ u) :
    rateLog t q ≤ rateLog u q :=
  Real.log_le_log (by have := div_nonneg ht.le hρ; positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_right hu hρ))

theorem proposal (ht : 0 < t) (hu : t ≤ u) (hh : 0 ≤ h) (hD : 1 ≤ D)
    (hR : D ≤ R) (hk : request B t h R D ≤ k * B.κ) :
    Budget B h u R D k := by
  have hR' := zero_lt_one.trans_le (hD.trans hR)
  have hκ := B.contrast
  have hm : 0 ≤ k*B.κ := by positivity
  have hu' := ht.trans_le hu
  obtain ⟨h₁,h₂,h₃⟩ := request_parts B ht hh hD hR hk
  refine ⟨hu',hh,hD,hR,((div_le_iff₀ ht).mp h₁).trans
    (mul_le_mul_of_nonneg_left hu hm),?_,?_,?_⟩
  · refine le_trans (b := k * B.κ * t^2) ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.le hu _) hm)
    have hρ := fog_ge ht B.rho_nonneg
    have he := (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hρ ht.le) hR'.le).trans h₂
    rw [div_div,← sq,← mul_div_assoc] at he
    exact (div_le_iff₀ (by positivity)).mp he
  · intro hρ
    have hl := rateLog_pos ht hρ
    rw [fog,div_div,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h₂
    refine h₂.trans ?_
    rw [mul_comm (rateLog t B.ρ),← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu hm) (rateLog_mono ht hρ.le hu)
      hl.le (by positivity)
  intro hh'
  rw [surcharge,ite_eq_right hh'.ne',← mul_div_assoc,div_le_iff₀ (by positivity)] at h₃
  apply le_of_mul_le_mul_right _ ht
  have hu₀ := mul_le_mul_of_nonneg_right h₃ hu'.le
  have hu₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hh) hR'.le
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ k*B.κ*t*u)]

#print axioms proposal

end Dark
end QuantumLearning.Stationary
