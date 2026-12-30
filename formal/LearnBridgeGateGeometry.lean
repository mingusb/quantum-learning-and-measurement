import LearnBridgeGateCapped

/-!
# Euclidean distances and a uniform noise envelope from the projected spectrum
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

def gap (U V : Feature ι) := Original.size (U-V)

theorem gap_eq (U V : Feature ι) :
    gap U V = ‖(WithLp.toLp 2 U : EuclideanSpace ℂ (Dark.Index ι)) - WithLp.toLp 2 V‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

theorem gap_nn (U V : Feature ι) : 0 ≤ gap U V := Original.size_nonneg _

theorem gap_comm (U V : Feature ι) : gap U V = gap V U := by
  rw [gap_eq,gap_eq,norm_sub_rev]

theorem triangle (U V W : Feature ι) : gap U W ≤ gap U V + gap V W := by
  rw [gap_eq,gap_eq,gap_eq]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

def scale (ι : Type) [Fintype ι] (M s : ℝ) :=
  1 + traceFactor ι * (1 + Project.smoothCost ι M s)

theorem smoothCost_nn (ι : Type) [Fintype ι] (hm : 0 ≤ M) (s : ℝ) :
    0 ≤ Project.smoothCost ι M s := by
  have := Project.amp_nn s
  unfold Project.smoothCost Original.dimension
  positivity

theorem scale_ge (ι : Type) [Fintype ι] (hm : 0 ≤ M) (s : ℝ) : 1 ≤ scale ι M s := by
  have := smoothCost_nn ι hm s
  unfold scale traceFactor
  exact le_add_of_nonneg_right (by positivity)

structure Geometry (P : Spectrum ι M) (n : ℤ) (W : Feature ι) (v h : ℝ) : Prop where
  lower : 1 ≤ v
  nonneg : 0 ≤ h
  trace : P.both n ≤ v * (h + gap (target P n) W)

theorem projection (hp : Moment P s) (a : Project.Index ℓ) :
    Geometry P a.val (Project.project s (Project.field P ℓ) a) (scale ι M s)
      (Project.height s ℓ) := by
  have hm := P.nonneg
  have hs := smoothCost_nn ι hm s
  have ht := Project.height_nn s ℓ
  have hc : 0 ≤ traceFactor ι := by unfold traceFactor; positivity
  have he := Project.projected_field hp a
  set V := Project.project s (Project.field P ℓ) a
  have hu := gap_nn (target P a.val) V
  refine ⟨scale_ge ι hm s,ht,?_⟩
  have hv := baseline_power P a.val (show radius V ≤
    traceFactor ι * (Project.smoothCost ι M s * Project.height s ℓ) from
      mul_le_mul_of_nonneg_left ((Original.norm_size _).trans he) hc)
  have hn : near (target P a.val) V ≤ traceFactor ι * gap (target P a.val) V :=
    mul_le_mul_of_nonneg_left (Original.norm_size _) hc
  unfold scale
  linarith [mul_nonneg hc ht,mul_nonneg (mul_nonneg hc hs) hu]

def weight (T : Tuning M G) (v : ℝ) := Dark.level T * v

theorem weight_ge (T : Tuning M G) (hv : 1 ≤ v) : 1 ≤ weight T v :=
  one_le_mul_of_one_le_of_one_le (level_one T) hv

theorem Geometry.proxy (hg : Geometry P n U v h) (B : BinaryDevice) (T : Tuning M G)
    (z : Menu ι) : Proxy B (weight T v) (h + gap (target P n) U)
      (weightAt T P n z) (ideal T P n z) :=
  lift_proxy (Dark.proxy B T P n z) hg.lower hg.trace

#print axioms triangle
#print axioms projection

end Gate
end Dark
end QuantumLearning.Stationary
