import DustFocusOpposite
import DustProbability

/-!
# Contact probabilities for an affine separation map and an integrable selection function
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open scoped Real

def action (A : Mat) : ℂ →ₗ[ℝ] ℂ := Matrix.toLin Complex.basisOneI Complex.basisOneI A

def probability (R : ℝ) (k : ℂ → ℝ) (A : Mat) (y : ℂ) :=
  (∫ z in reference R, k (action A z + y)) / volume.real (reference R)

/-- The entire selected population is included, with no clipping at the edge. -/
def Includes (R : ℝ) (k : ℂ → ℝ) (A : Mat) (y : ℂ) :=
  ∀ z ∉ reference R, k (action A z + y) = 0

variable {R : ℝ} {A : Mat} {k : ℂ → ℝ} {y : ℂ}

theorem area_action (A : Mat) : LinearMap.det (action A) = A.det :=
  LinearMap.det_toLin _ _

theorem whole_integral (hk : Integrable k) (ha : 0 < A.det) (y : ℂ) :
    (∫ z : ℂ, k (action A z + y)) = A.det⁻¹*(∫ z, k z) := by
  have hd : LinearMap.det (action A) ≠ 0 := by rw [area_action]; exact ha.ne'
  have hem := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  rw [area_action,abs_of_pos (inv_pos.mpr ha)] at hem
  have hc : AEStronglyMeasurable (fun z => k (z+y)) (Measure.map (action A) volume) := by
    rw [hem]
    exact ((hk.comp_add_right y).smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable
  have e := integral_map (action A).continuous_of_finiteDimensional.aemeasurable hc
  rw [hem,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr ha).le,
    smul_eq_mul,integral_add_right_eq_self] at e
  exact e.symm

theorem affine (hr : 0 < R) (hk : Integrable k) (ha : 0 < A.det) (hi : Includes R k A y) :
    probability R k A y = ((∫ z, k z)/(π*R^2)) / A.det := by
  have hv : volume.real (reference R) = R^2*π := disk_area hr.le
  unfold probability
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hi,whole_integral hk ha,hv]
  ring

end QuantumLearning.Receiver.Grain.Focus

#print axioms QuantumLearning.Receiver.Grain.Focus.area_action
#print axioms QuantumLearning.Receiver.Grain.Focus.whole_integral
#print axioms QuantumLearning.Receiver.Grain.Focus.affine

