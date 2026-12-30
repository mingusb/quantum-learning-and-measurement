import LearnBridgeMeshSnap

/-!
# Integration over the truncated rounding cells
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

variable {E : Type} [NormedAddCommGroup E]
    {ν : Measure ℝ} {F : ℝ → ℝ → E}

def clipped (R h : ℝ) (F : ℝ → ℝ → E) (w : ℝ) :=
  if |w| ≤ R then F (snap h w) w else 0

theorem collapse (hh : 0 < h) (R : ℝ) (F : ℝ → ℝ → E) :
    (fun w => ∑ a : sites R h, (cell R h a.val).indicator (F a.val) w) =
      clipped R h F := by
  funext w
  by_cases hw : |w| ≤ R
  · let a : sites R h := ⟨snap h w,snap_mem hh hw⟩
    rw [sum_eq_single_of_mem a (mem_univ a),clipped,ite_eq_left hw,
      Set.indicator_of_mem (show w ∈ cell R h a.val from ⟨hw,rfl⟩)]
    intro b _ hb
    exact Set.indicator_of_notMem (fun e : w ∈ cell R h b.val => hb (Subtype.ext e.2.symm)) _
  rw [clipped,ite_eq_right hw]
  exact sum_eq_zero fun a _ =>
    Set.indicator_of_notMem (fun e : w ∈ cell R h a.val => hw e.1) _

theorem clipped_int (hh : 0 < h) (R : ℝ) (hf : ∀ x, Integrable (F x) ν) :
    Integrable (clipped R h F) ν := by
  rw [← collapse hh]
  exact integrable_finsetSum _ fun a _ => (hf a.val).indicator (cell_measurable _ _ _)

theorem collect [NormedSpace ℝ E] (hh : 0 < h) (R : ℝ) (hf : ∀ x, Integrable (F x) ν) :
    (∑ a : sites R h, ∫ w in cell R h a.val, F a.val w ∂ν) =
      ∫ w, clipped R h F w ∂ν := by
  rw [← collapse hh,integral_finsetSum _ fun a _ =>
    (hf a.val).indicator (cell_measurable _ _ _)]
  exact sum_congr rfl fun _ _ => (integral_indicator (cell_measurable _ _ _)).symm

#print axioms collapse
#print axioms collect

end Mesh
end Bands
end QuantumLearning.Stationary
