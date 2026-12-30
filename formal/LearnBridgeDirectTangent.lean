import LearnBridgeDirectFinite

/-!
# A global quadratic minorant of the relative entropy integrand
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Direct
open scoped Classical
open ProductTest Calibration
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type} {μ ν : Measure Ω}

def cubicBase (r : ℝ) : ℝ := 1 + r + r^2/3
def remainder (r : ℝ) : ℝ := Real.log (cubicBase r) - r + r^2/6

theorem cubic_pos (r : ℝ) : 0 < cubicBase r := by
  unfold cubicBase
  nlinarith [sq_nonneg (2*r+3)]

theorem remainder_deriv (r : ℝ) :
    HasDerivAt remainder (r^3/(9*cubicBase r)) r := by
  have hr := hasDerivAt_id' r
  have hd : HasDerivAt (fun y : ℝ => y^2) (2*r) r := by
    simpa using (hasDerivAt_pow 2 r)
  have hb : HasDerivAt cubicBase (1+2*r/3) r := (hr.const_add 1).add (hd.div_const 3)
  have hh := ((hb.log (cubic_pos r).ne').sub hr).add (hd.div_const 6)
  have hz := (cubic_pos r).ne'
  convert hh using 1
  · rfl
  field_simp
  unfold cubicBase
  ring

theorem cubic_log (r : ℝ) : r - r^2/6 ≤ Real.log (cubicBase r) := by
  have h : Differentiable ℝ remainder := fun x => (remainder_deriv x).differentiableAt
  suffices remainder 0 ≤ remainder r by
    simp [remainder,cubicBase] at this
    unfold cubicBase
    linarith
  rcases le_total 0 r with hpos|hneg
  · have hm : MonotoneOn remainder (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) h.continuous.continuousOn
        h.differentiableOn
      intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      rw [(remainder_deriv x).deriv]
      exact div_nonneg (pow_nonneg hx' _) (mul_pos (by norm_num) (cubic_pos x)).le
    exact hm Set.self_mem_Ici hpos hpos
  · have hm : AntitoneOn remainder (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _) h.continuous.continuousOn
        h.differentiableOn
      intro x hx
      have hx' : x ≤ 0 := interior_subset hx
      rw [(remainder_deriv x).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx')
        (mul_pos (by norm_num) (cubic_pos x)).le
    exact hm hneg Set.self_mem_Iic hneg

theorem minorant {x : ℝ} (hx : 0 ≤ x) (r : ℝ) :
    (r-r^2/6)*x - (r+r^2/3) ≤ klFun x := by
  have hh := mul_le_mul_of_nonneg_right (cubic_log r) hx
  have ht := cubic_pos r
  have he : Real.log (cubicBase r) * x - (cubicBase r-1) ≤ klFun x := by
    obtain he|he := hx.eq_or_lt
    · subst x
      simp [klFun]
      linarith
    have hi := mul_nonneg ht.le (klFun_nonneg (div_nonneg hx ht.le))
    rw [klFun,Real.log_div he.ne' ht.ne'] at hi
    field_simp at hi
    unfold klFun
    linarith
  rw [show r+r^2/3 = cubicBase r - 1 by unfold cubicBase;ring]
  linarith

#print axioms minorant

end Direct
end QuantumLearning.Stationary.Info
