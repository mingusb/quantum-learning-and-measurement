import ResetBridgeFringeMetric

/-!
# The exact maximum over equatorial quadratures
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Fringe

variable {z u w : ℂ}


theorem metric_gap (hz : ‖z‖ < 1) (u w : ℂ) :
    value z u * variance z w - (w*u).re^2 =
      (1-‖z‖^2) * (w*conj (normal z u)).im^2 := by
  rw [← weighted hz,mul_comm,← normal_identity hz]
  exact determinant z w (normal z u)

theorem metric_bound (hz : ‖z‖ < 1) (u w : ℂ) :
    (w*u).re^2 ≤ value z u * variance z w := by
  rw [← sub_nonneg,metric_gap hz]
  exact mul_nonneg (positive_gap hz).le (sq_nonneg _)

theorem value_nonneg (hz : ‖z‖ < 1) (u : ℂ) : 0 ≤ value z u :=
  add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (positive_gap hz).le)

theorem value_controls (hz : ‖z‖ < 1) (u : ℂ) : Controls z u (√(value z u)) := by
  intro w
  rw [Real.sq_sqrt (value_nonneg hz u)]
  exact metric_bound hz u w

lemma unit_line (g : ℂ) : ∃ w : ℂ, ‖w‖ = 1 ∧ (w*conj g).im = 0 := by
  obtain ⟨w,hw,he⟩ := Phase.align (conj g)
  have hn := congrArg norm hw
  rw [norm_mul,Complex.norm_conj,norm_one] at hn
  exact ⟨w,by nlinarith only [hn,norm_nonneg w],by rw [he,Complex.ofReal_im]⟩

theorem optimum (hz : ‖z‖ < 1) (u : ℂ) :
    IsGreatest (quotient z u '' {w | ‖w‖ = 1}) (value z u) := by
  constructor
  · obtain ⟨w,hw,he⟩ := unit_line (normal z u)
    have h := metric_gap hz u w
    rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_eq_zero,variance,hw,one_pow] at h
    exact ⟨w,hw,(div_eq_iff (positive_denominator hz hw).ne').mpr h.symm⟩
  · rintro _ ⟨w,hw,rfl⟩
    have h := metric_bound hz u w
    change ‖w‖ = 1 at hw
    rw [variance,hw,one_pow] at h
    exact (div_le_iff₀ (positive_denominator hz hw)).mpr h

theorem measurement_bound {Ω : Type} [Fintype Ω] {E : Ω → Mat Q}
    (hz : ‖z‖ < 1) (u : ℂ) (he : ∀ i, (E i).PosSemidef) (ht : ∑ i, E i = 1) :
    oneFisher E (state z) (differential u) ≤ value z u :=
  (povm_bound hz.le (value_controls hz u) he ht).trans_eq (Real.sq_sqrt (value_nonneg hz u))

end QuantumLearning.GuardedPhase.Fringe

#print axioms QuantumLearning.GuardedPhase.Fringe.optimum
#print axioms QuantumLearning.GuardedPhase.Fringe.measurement_bound
