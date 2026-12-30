import DustDiskMoment

/-!
# Second moment of every linear component on a uniform disk
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

open scoped Real

def quarter : Circle := ⟨Complex.I,by
  change Complex.I ∈ Metric.sphere (0:ℂ) 1
  simp⟩

theorem quarter_integral (r : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    (∫ z in reference r, f (Complex.I*z)) = ∫ z in reference r, f z := by
  let L := rotation quarter
  have h : L ⁻¹' reference r = reference r := by
    ext z
    rw [mem_preimage,reference_member,reference_member,LinearIsometryEquiv.norm_map]
  have hm : MeasurableSet (reference r) := measurableSet_closedBall
  have e := setIntegral_map (μ := volume) (g := L) hm hf.aestronglyMeasurable
    L.continuous.aemeasurable
  rw [h,L.measurePreserving.map_eq] at e
  exact e.symm

theorem wedge_sum (z w : ℂ) :
    wedge z w^2 + wedge (Complex.I*z) w^2 = ‖w‖^2*‖z‖^2 := by
  simp [wedge,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem wedge_cont (w : ℂ) : Continuous (fun z => wedge z w^2) := by
  unfold wedge
  fun_prop

theorem wedge_moment (hr : 0 < r) (w : ℂ) :
    (∫ z in reference r, wedge z w ^ 2) = ‖w‖^2*(π*r^4/4) := by
  let f := fun z => wedge z w^2
  have hf : Continuous f := wedge_cont w
  have hk : IsCompact (reference r) := isCompact_closedBall _ _
  have ha := hf.continuousOn.integrableOn_compact (μ := volume) hk
  have hb : IntegrableOn (fun z => f (Complex.I*z)) (reference r) :=
    (hf.comp (continuous_const.mul continuous_id')).continuousOn.integrableOn_compact hk
  have h : (∫ z in reference r, f z + f (Complex.I*z)) =
      ‖w‖^2*(π*r^4/2) := by
    simp_rw [show ∀ z, f z + f (Complex.I*z) = ‖w‖^2*‖z‖^2 from fun z => wedge_sum z w]
    rw [integral_const_mul,moment_disk hr]
  rw [integral_add ha hb,quarter_integral r hf] at h
  change (∫ z in reference r, f z) = _
  linarith only [h]

end QuantumLearning.Receiver.Grain.Population

#print axioms QuantumLearning.Receiver.Grain.Population.quarter_integral
#print axioms QuantumLearning.Receiver.Grain.Population.wedge_sum
#print axioms QuantumLearning.Receiver.Grain.Population.wedge_cont
#print axioms QuantumLearning.Receiver.Grain.Population.wedge_moment

