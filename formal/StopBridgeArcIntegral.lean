import StopBridgeArcSegment
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

def primitive (t : ℝ) := (2*π)⁻¹ * -(cos (t/2) / sin (t/2))

theorem aperture.sin_pos (hr : aperture r) (ht : t ∈ Set.uIcc (2*r) (2*π-2*r)) :
    0 < sin (t/2) := by
  rw [Set.uIcc_of_le hr.ordered] at ht
  exact sin_pos_of_pos_of_lt_pi (by linarith [hr.1,ht.1]) (by linarith [hr.1,ht.2])

theorem density_primitive (ht : 0 < sin (t/2)) :
    HasDerivAt primitive (density t) t := by
  have h := (hasDerivAt_id' t).div_const 2
  convert (((h.cos.div h.sin ht.ne').neg).const_mul (2*π)⁻¹) using 1 <;> try rfl
  rw [density,gap_half]
  field_simp
  nlinarith [sin_sq_add_cos_sq (t/2)]

theorem aperture.integrable (hr : aperture r) :
    IntervalIntegrable density volume (2*r) (2*π-2*r) := by
  refine ContinuousOn.intervalIntegrable ?_
  have hg : Continuous gap := continuous_const.sub continuous_cos
  refine continuousOn_const.div hg.continuousOn ?_
  intro t ht
  change gap t ≠ 0
  rw [gap_half]
  have hp := hr.sin_pos ht
  positivity

theorem aperture.integral (hr : aperture r) :
    ∫ t in segment r, density t = cos r / (π * sin r) := by
  rw [segment,← intervalIntegral.integral_of_le hr.ordered,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ ht => density_primitive (hr.sin_pos ht))
      hr.integrable,primitive,primitive,show (2*π-2*r)/2=π-r by ring,
    show 2*r/2=r by ring,sin_pi_sub,cos_pi_sub]
  ring

theorem aperture.mass (hr : aperture r) :
    ∫⁻ t in segment r, ENNReal.ofReal (density t) = ENNReal.ofReal (cos r / (π * sin r)) := by
  rw [← hr.integral]
  exact (ofReal_integral_eq_lintegral_ofReal hr.integrable.1
    (.of_forall density_nonneg)).symm

#print axioms density_primitive
#print axioms aperture.mass
end Phase.Certification.Integrated
