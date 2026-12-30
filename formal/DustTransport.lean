import DustEndpoint
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The real linear map from one transverse impact plane to the next
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem add_motion (z w : ℂ) :
    Trajectory vacuum earth finish (track z + track w) (speed z + speed w) := by
  have h := (motion z).1
  have g := (motion w).1
  refine ⟨fun t ht => (h.position t ht).add (g.position t ht),fun t ht => ?_⟩
  simpa only [vacuum,pull,Pi.add_apply,map_add,mul_add,zero_add] using!
    (h.acceleration t ht).add (g.acceleration t ht)

theorem scale_motion (c : ℝ) (z : ℂ) :
    Trajectory vacuum earth finish (c • track z) (c • speed z) := by
  have h := (motion z).1
  refine ⟨fun t ht => (h.position t ht).const_smul c,fun t ht => ?_⟩
  have he : c • (vacuum t (track z t) (speed z t) + pull (earth t) (track z t)) =
      vacuum t ((c • track z) t) ((c • speed z) t) + pull (earth t) ((c • track z) t) := by
    simp only [vacuum,pull,zero_add,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    ring
  rw [← he]
  exact (h.acceleration t ht).const_smul c

def transport : ℂ →ₗ[ℝ] ℂ where
  toFun := endpoint
  map_add' z w := by
    have he := agrees (z := z+w) (add_motion z w)
      (by simp only [Pi.add_apply,(motion z).2.1,(motion w).2.1])
      (by simp only [Pi.add_apply,(motion z).2.2,(motion w).2.2,add_zero])
    exact (he (right_mem_Icc.mpr duration_pos.le)).symm
  map_smul' c z := by
    have he := agrees (z := c • z) (scale_motion c z)
      (by simp only [Pi.smul_apply,(motion z).2.1])
      (by simp only [Pi.smul_apply,(motion z).2.2,smul_zero])
    exact (he (right_mem_Icc.mpr duration_pos.le)).symm

theorem transport_apply (z : ℂ) : transport z = endpoint z := rfl

def detPlane := LinearMap.det transport

theorem plane_formula :
    detPlane = (endpoint 1).re*(endpoint Complex.I).im -
      (endpoint Complex.I).re*(endpoint 1).im := by
  rw [detPlane,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,transport_apply]

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.add_motion
#print axioms QuantumLearning.Receiver.Grain.scale_motion
#print axioms QuantumLearning.Receiver.Grain.transport_apply
#print axioms QuantumLearning.Receiver.Grain.plane_formula

