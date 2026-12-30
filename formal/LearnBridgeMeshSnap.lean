import LearnBridgeMeshModel
import Mathlib.MeasureTheory.Function.Floor

/-!
# A finite mesh rounded toward zero with explicit spacing
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Bands
namespace Mesh
open Spectrum
open scoped Classical
variable {s M G t u v h w x R δ C : ℝ} {ℓ J p : ℕ} {n : ℤ} {A : Finset ℝ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M}

def point (h : ℝ) (a : Bool × ℕ) := if a.1 then -(a.2*h) else a.2*h

def sites (R h : ℝ) :=
  (univ ×ˢ range (⌈R/h⌉₊+1)).image (point h)

def snap (h w : ℝ) : ℝ :=
  if w < 0 then -(⌊|w|/h⌋₊ * h) else ⌊|w|/h⌋₊ * h

theorem snap_mem (hh : 0 < h) (hw : |w| ≤ R) : snap h w ∈ sites R h := by
  have he := (Nat.floor_le (div_nonneg (abs_nonneg w) hh.le)).trans
    ((div_le_div_of_nonneg_right hw hh.le).trans (Nat.le_ceil _))
  refine mem_image.mpr ⟨(decide (w < 0),⌊|w|/h⌋₊),mem_product.mpr
    ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp he))⟩,?_⟩
  simp [point,snap]

theorem bracket (hh : 0 < h) (w : ℝ) : |snap h w| ≤ |w| ∧ |w - snap h w| ≤ h := by
  have hl := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (abs_nonneg w) hh.le))
  have hu := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (|w|/h))
  have ha : 0 ≤ (⌊|w|/h⌋₊:ℝ)*h := by positivity
  by_cases he : w < 0
  · rw [snap,ite_eq_left he,abs_neg,abs_of_nonneg ha]
    refine ⟨hl,abs_le.mpr ?_⟩
    rw [abs_of_neg he] at hl hu ⊢
    constructor <;> linarith
  rw [snap,ite_eq_right he,abs_of_nonneg ha]
  refine ⟨hl,abs_le.mpr ?_⟩
  rw [abs_of_nonneg (le_of_not_gt he)] at hl hu ⊢
  constructor <;> linarith

theorem snap_profile (hh : 0 < h) (hs : 0 < s) (w : ℝ) :
    profile s (snap h w) ≤ profile s w :=
  add_le_add le_rfl (Real.rpow_le_rpow (abs_nonneg _) (bracket hh w).1 hs.le)

theorem snap_measurable (h : ℝ) : Measurable (snap h) := by
  unfold snap
  have hv : Measurable (fun w : ℝ => (⌊|w|/h⌋₊:ℝ)*h) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ)*h)).comp
      (continuous_abs.measurable.div_const h).nat_floor
  exact Measurable.ite measurableSet_Iio hv.neg hv

def cell (R h a : ℝ) := {w : ℝ | |w| ≤ R ∧ snap h w = a}

theorem cell_measurable (R h a : ℝ) : MeasurableSet (cell R h a) :=
  (measurableSet_le continuous_abs.measurable measurable_const).inter
    ((snap_measurable h) (measurableSet_singleton _))

#print axioms bracket
#print axioms snap_mem
#print axioms cell_measurable

end Mesh
end Bands
end QuantumLearning.Stationary
