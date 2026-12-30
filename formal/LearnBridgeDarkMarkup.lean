import LearnBridgeDarkReportFee
import LearnBridgeUnrestrictedDetector

/-!
# Uniformity in the number of batches under accuracy rescaling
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

open Lines.Visible (darkPrice fixedBonus overhead overhead_nonneg)

def cutoffRatio (s A : ℝ) := 4 * A^(s⁻¹)

theorem cutoffRatio_ge (hs : 0 < s) (hA : 1 ≤ A) : 1 ≤ cutoffRatio s A := by
  have hl := Real.one_le_rpow hA (by positivity : 0 ≤ s⁻¹)
  unfold cutoffRatio
  linarith

theorem band_width (hd : Cover s δ J) (hA : 1 ≤ A) (he : ε = A*δ) :
    2*size J ≤ cutoffRatio s A * extent s ε := by
  have hδ := hd.accuracy
  have ha := zero_lt_one.trans_le hA
  refine (mul_le_mul_of_nonneg_left hd.max_size (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [he,cutoffRatio,extent,extent,Real.mul_rpow ha.le hδ.le,Real.rpow_neg ha.le]
  have hh : 0 < A^(s⁻¹) := by positivity
  field_simp
  ring

theorem log_depth {L C : ℝ} (hx : 1 ≤ x) (hL : 1 ≤ L) (hC : 1 ≤ C) (h : x ≤ C*L)
    (r : ℕ) :
    Info.depth (r+1) x ≤ (1+Real.log C) * Info.depth (r+1) L := by
  refine (Info.depth_factor hx hL hC h r).trans ?_
  linarith [le_mul_of_one_le_right (Real.log_nonneg hC) (Info.depth_one (r+1) hL)]

def noiseMarkup (s A : ℝ) := (1 + Real.log (cutoffRatio s A)) * (2*A)

theorem noiseMarkup_ge (hs : 0 < s) (hA : 1 ≤ A) : 1 ≤ noiseMarkup s A :=
  one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (Real.log_nonneg (cutoffRatio_ge hs hA))) (by linarith)

theorem adjusted_search (B : BinaryDevice) (r : ℕ) (hd : Cover s δ J)
    (hA : 1 ≤ A) (he : ε = A*δ) (he' : ε ≤ 1) :
    1 + Info.depth (r+1) (2*size J) * fog δ B.ρ ≤
      noiseMarkup s A * (1 + overhead B.ρ ε (extent s ε) (r+1)) := by
  have hδ := hd.accuracy
  have hx := (search_size J).le
  have hs := hd.positive
  have hl := band_width hd hA he
  have hu := cutoffRatio_ge hs hA
  have hε : δ ≤ ε := he ▸ le_mul_of_one_le_left hδ.le hA
  have h₁ := Lines.extent_one hs (hδ.trans_le hε) he'
  have hd₁ := log_depth hx h₁ hu hl r
  have hf := fog_adjust hδ hε B.rho_nonneg
  rw [show ε / δ = A by rw [he]; field_simp] at hf
  rw [mul_add (noiseMarkup _ _),mul_one]
  refine add_le_add (noiseMarkup_ge hs hA) ?_
  have hc := Real.log_nonneg hu
  have hq := Info.depth_one (r+1) h₁
  refine (mul_le_mul hd₁ hf (fog_nonneg hδ B.rho_nonneg)
    (mul_nonneg (by positivity) (zero_le_one.trans hq))).trans_eq ?_
  unfold noiseMarkup fog rateLog overhead
  ring

#print axioms band_width
#print axioms adjusted_search

end Dark
end QuantumLearning.Stationary
