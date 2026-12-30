import LearnBridgeGateInterpolation

/-!
# The screening term with the iterated logarithm is summable at the final rate
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0:ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}
variable {steps : Fin (L+1) → ℕ}

theorem quota_start (B : BinaryDevice) (hd : Cover s δ J) (hℓ : ℓ ≤ J) (N : ℕ) :
    startup B (Project.quota s δ J ℓ) (extent ℓ) N ≤
      2 * ((zoom J ℓ)^((1:ℝ)/2)) * startup B δ (extent J) N := by
  have hδ := hd.accuracy
  have ht := Project.quota_pos s hδ J ℓ
  have hh : 1 ≤ extent ℓ := (by norm_num : (1:ℝ) ≤ 2).trans (extent_ge ℓ)
  have hs := startup_pos B hδ hh N
  have hx : extent ℓ ≤ extent J := mul_le_mul_of_nonneg_left (size_mono hℓ) zero_le_two
  have hu : startup B δ (extent ℓ) N ≤ startup B δ (extent J) N :=
    div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Info.depth_mono _ hh hx) (fog_nonneg hδ B.rho_nonneg))) hδ.le
  refine (startup_adjust B ht (Project.quota_le hd.positive hδ hℓ) hh N).trans ?_
  rw [← coarse_ratio_sq hδ]
  have hc := coarse_pos hδ J ℓ
  have hv := hs.trans_le hu
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hδ.le hc (quota_coarse _ _ _ _)) 2) zero_le_two) hu hs.le
    (by positivity)

def interim (B : BinaryDevice) (s δ : ℝ) (J N ℓ : ℕ) :=
  startup B (Project.quota s δ J ℓ) (extent ℓ) N *
    (size ℓ + ceiling (extent ℓ)^2 * surplus s (Project.quota s δ J ℓ) ℓ)

def interimCost (s : ℝ) := 2 * (1 + 2 * absorption (tiltPower s))

theorem interimCost_nn (hs : 0 < s) : 0 ≤ interimCost s := by
  have := absorption_pos (tiltPower_pos hs)
  unfold interimCost
  positivity

theorem first_line (B : BinaryDevice) (hd : Cover s δ J) (hℓ : ℓ ≤ J) (N : ℕ) :
    interim B s δ J N ℓ ≤ interimCost s * (scanVolume B δ J N * edge J ℓ) := by
  have hz := zoom_pos J ℓ
  have hf := surplus_nn s (Project.quota_pos s hd.accuracy J ℓ) ℓ
  have hu := startup_pos B hd.accuracy (search_size J).le N
  have hb := size_pos ℓ
  refine (mul_le_mul (quota_start B hd hℓ N) (interpolate hd hℓ)
    (by positivity) (by unfold extent; positivity)).trans_eq ?_
  have he : zoom J ℓ ^ ((1:ℝ)/2) * zoom J ℓ ^ ((1:ℝ)/4) * size ℓ =
      size J * edge J ℓ := by
    rw [← Real.rpow_add hz,mul_comm,zoom_reverse]
    unfold edge
    norm_num
  rw [scanVolume,interimCost,extent]
  linear_combination 2 * (1+2*absorption (tiltPower s)) * startup B δ (2*size J) N * he

theorem bill (B : BinaryDevice) (hd : Cover s δ J) (N : ℕ) :
    ∑ ℓ ∈ range (J+1), interim B s δ J N ℓ ≤
      interimCost s * geom (1/4) * scanVolume B δ J N := by
  have hc := interimCost_nn hd.positive
  have hu := scanVolume_pos B hd.accuracy J N
  refine (sum_le_sum fun ℓ hℓ => first_line B hd
    (Nat.le_of_lt_succ (mem_range.mp hℓ)) N).trans ?_
  rw [← mul_sum,← mul_sum,mul_assoc,mul_comm (geom _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (edge_sum J) hu.le) hc

#print axioms bill

end Gate
end Dark
end QuantumLearning.Stationary
