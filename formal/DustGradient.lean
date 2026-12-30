import DustStretch

/-!
# A smooth quadratic profile on the impact plane
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

open scoped Real

def eastLaw (r ε : ℝ) (z : ℂ) := 1 - ε/(4*r^2)*z.re^2

theorem east_smooth (r ε : ℝ) : ContDiff ℝ ⊤ (eastLaw r ε) := by
  exact contDiff_const.sub (contDiff_const.mul (Complex.reCLM.contDiff.pow 2))

theorem east_integral (r ε : ℝ) : IntegrableOn (eastLaw r ε) (impact r) :=
  (east_smooth r ε).continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem east_permitted (hr : 0 < r) {ε : ℝ} (he : 0 ≤ ε) :
    eastLaw r ε ∈ permitted r (1-ε) 1 := by
  refine ⟨east_integral _ _,?_⟩
  intro z hz
  have hp := (Complex.abs_re_le_norm z).trans (impact_member.mp hz)
  have ht := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at ht
  have hh : ε/(4*r^2)*z.re^2 ≤ ε := by
    apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ε/(4*r^2))).trans
    field_simp
    linarith
  exact ⟨sub_le_sub_left hh _,sub_le_self _ (by positivity)⟩

theorem weighted_east (hr : 0 < r) (hs : s ⊆ impact r) (ε : ℝ) :
    weighted r s (eastLaw r ε) =
    fraction r s - (ε/(4*r^2) * (∫ z in s, z.re^2)) / ((2*r)^2*π) := by
  have h₁ := (const_integral r 1).mono_set hs
  have h₂ : IntegrableOn (fun z : ℂ => ε/(4*r^2)*z.re^2) s := by
    have h : Continuous (fun z : ℂ => ε/(4*r^2)*z.re^2) := by fun_prop
    exact (h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hs
  unfold weighted eastLaw fraction impact
  rw [integral_sub h₁ h₂,integral_const_mul,setIntegral_const,smul_eq_mul,mul_one,
    disk_area (by positivity),sub_div]

theorem east_change (hr : 0 < r) (hc : IntegrableOn c (impact r)) (ε : ℝ) :
    change r c (eastLaw r ε) = (newly r - missed r) - ε*(stretch-1)/64 := by
  have h := east_integral r ε
  have hp := Real.pi_pos
  unfold change
  rw [split_capture (meets_meas r) (enclosed r) hc h,
    split_capture (show MeasurableSet (reference r) from measurableSet_closedBall) (reference_inside hr) hc h,
    weighted_east hr (enclosed r),weighted_east hr (reference_inside hr),
    moment_ellipse hr,moment_east hr,count_difference hr]
  field_simp
  ring

end QuantumLearning.Receiver.Grain.Population

#print axioms QuantumLearning.Receiver.Grain.Population.east_smooth
#print axioms QuantumLearning.Receiver.Grain.Population.east_integral
#print axioms QuantumLearning.Receiver.Grain.Population.east_permitted
#print axioms QuantumLearning.Receiver.Grain.Population.weighted_east
#print axioms QuantumLearning.Receiver.Grain.Population.east_change

