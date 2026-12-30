import DustUniformPath

/-!
# The real linear map for an arbitrary receiving interval
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable (p : Run)

theorem add_motion (z w : ℂ) :
    Trajectory vacuum p.E p.T (p.track z + p.track w) (p.speed z + p.speed w) := by
  have h := (p.motion z).1
  have g := (p.motion w).1
  refine ⟨fun t ht => (h.position t ht).add (g.position t ht),fun t ht => ?_⟩
  simpa only [vacuum,pull,Pi.add_apply,map_add,mul_add,zero_add] using!
    (h.acceleration t ht).add (g.acceleration t ht)

theorem scale_motion (c : ℝ) (z : ℂ) :
    Trajectory vacuum p.E p.T (c • p.track z) (c • p.speed z) := by
  have h := (p.motion z).1
  refine ⟨fun t ht => (h.position t ht).const_smul c,fun t ht => ?_⟩
  have he : c • (vacuum t (p.track z t) (p.speed z t) + pull (p.E t) (p.track z t)) =
      vacuum t ((c • p.track z) t) ((c • p.speed z) t) + pull (p.E t) ((c • p.track z) t) := by
    simp only [vacuum,pull,zero_add,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    ring
  rw [← he]
  exact (h.acceleration t ht).const_smul c

def transport : ℂ →ₗ[ℝ] ℂ where
  toFun := p.endpoint
  map_add' z w := by
    have he := p.agrees (z := z+w) (p.add_motion z w)
      (by simp only [Pi.add_apply,(p.motion z).2.1,(p.motion w).2.1])
      (by simp only [Pi.add_apply,(p.motion z).2.2,(p.motion w).2.2,add_zero])
    exact (he p.last_time).symm
  map_smul' c z := by
    have he := p.agrees (z := c • z) (p.scale_motion c z)
      (by simp only [Pi.smul_apply,(p.motion z).2.1])
      (by simp only [Pi.smul_apply,(p.motion z).2.2,smul_zero])
    exact (he p.last_time).symm

theorem transport_apply (z : ℂ) : p.transport z = p.endpoint z := rfl

def detJ := LinearMap.det p.transport

theorem plane_formula :
    p.detJ = (p.endpoint 1).re*(p.endpoint Complex.I).im -
      (p.endpoint Complex.I).re*(p.endpoint 1).im := by
  rw [detJ,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,transport_apply]
end Run

end QuantumLearning.Receiver.Grain.Uniform

#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.add_motion
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.scale_motion
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.transport_apply
#print axioms QuantumLearning.Receiver.Grain.Uniform.Run.plane_formula

