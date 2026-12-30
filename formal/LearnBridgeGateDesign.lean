import LearnBridgeGateMean

/-!
# A single specified protocol for all bands up to the dyadic cutoff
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

def extent (ℓ : ℕ) := 2 * size ℓ

theorem extent_ge (ℓ : ℕ) : 2 ≤ extent ℓ := by unfold extent; linarith [size_one ℓ]

def rounds (N ℓ : ℕ) := (trim (extent_ge ℓ) N).choose

theorem rounds_trim (N ℓ : ℕ) : Trim (extent ℓ) N (rounds N ℓ) :=
  (trim (extent_ge ℓ) N).choose_spec

def inspection (B : BinaryDevice) (s δ : ℝ) (N J ℓ : ℕ) :=
  orders B (Project.quota s δ J ℓ) (Project.height s ℓ) (extent ℓ) (rounds N ℓ)

def reportingRule (B : BinaryDevice) (s δ : ℝ) (N J ℓ : ℕ) :=
  Reporting.report B s (Project.quota s δ J ℓ) δ ℓ (N == 0)

theorem approved (B : BinaryDevice) (hd : Cover s δ J) (N : ℕ) (hℓ : ℓ ≤ J) :
    Valid B (Project.quota s δ J ℓ) (Project.height s ℓ) (extent ℓ) N
      (inspection B s δ N J ℓ) :=
  valid B (Project.quota_pos _ hd.accuracy _ _)
    ((Project.quota_le hd.positive hd.accuracy hℓ).trans hd.small)
    (Project.height_nn _ _) (rounds_trim N ℓ)

def floorLoss (s δ : ℝ) (J p ℓ : ℕ) := Project.quota s δ J ℓ ^ p / size ℓ^2

theorem floor_sum (hd : Cover s δ J) (p : ℕ) :
    ∑ ℓ ∈ range (J+1), ∑ _ : Project.Index ℓ, floorLoss s δ J p ℓ ≤
      4 * geom 1 * δ^p := by
  have hδ := hd.accuracy
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (geom_sum (J+1) zero_lt_one) (by norm_num : (0:ℝ) ≤ 4))
      (pow_nonneg hδ.le p))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun ℓ hℓ => ?_
  have hb := size_pos ℓ
  have ht := Project.quota_pos s hδ J ℓ
  rw [sum_const,card_univ,nsmul_eq_mul,floorLoss,dyad_one]
  refine (mul_le_mul (Project.card _)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.le
      (Project.quota_le hd.positive hδ (Nat.le_of_lt_succ (mem_range.mp hℓ))) p) (sq_nonneg _))
    (by positivity) (by positivity)).trans_eq ?_
  field_simp

variable [Nonempty ι]

def riskMode (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (s δ : ℝ) (N J j : ℕ) (a : Project.Index ℓ) :=
  lossAt B T P s (Project.quota s δ J ℓ) a (inspection B s δ N J ℓ)
    (reportingRule B s δ N J ℓ) j

theorem one_mode (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s)
    (hd : Cover s δ J) (N : ℕ) (hj : 1 ≤ j) (hℓ : ℓ ≤ J) (a : Project.Index ℓ) :
    riskMode B T P s δ N J j a ≤ riskCost T ι s j *
      (floorLoss s δ J (2*j) ℓ + Project.loss P s δ (2*j) J ℓ a +
        Project.risk B T P s (Project.quota s δ J ℓ) j a +
        Reporting.correction T P s δ ℓ j a.val (N == 0)) :=
  mode T hp hd.positive hd.accuracy (approved B hd N hℓ) a hj _

#print axioms one_mode

end Gate
end Dark
end QuantumLearning.Stationary
