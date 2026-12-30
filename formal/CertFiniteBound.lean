import CertFiniteFourth

/-!
# A real upper bound on each real part of the fourth moment
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem energy_nonneg (f : D → ℂ) : 0 ≤ energy f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem cross_sum_le (f : D → ℂ) (i j : D) :
    ((∑ x : Draw D, cross x i j * ((‖rowSum f x‖^2:ℝ):ℂ)) * (f i * conj (f j))).re ≤
      count D * (‖f i‖^2 * ‖f j‖^2 + if i=j then ‖f i‖^2 * energy f else 0) := by
  by_cases h : i=j
  · subst j
    rw [cross_diagonal,Complex.mul_conj',← Complex.ofReal_pow,
      ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re,ite_eq_left rfl]
    have hc := count_pos (D := D)
    nlinarith only [show 0 ≤ count D * (‖f i‖^2 * ‖f i‖^2) by positivity]
  · rw [cross_off f h,ite_eq_right h,add_zero]
    have he : (count D : ℂ) * (f j * conj (f i)) * (f i * conj (f j)) =
        (count D : ℂ) * ((f i * conj (f i))*(f j * conj (f j))) := by ring
    rw [he,Complex.mul_conj',Complex.mul_conj',← Complex.ofReal_pow,
      ← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]

theorem cross_sum_total (f : D → ℂ) :
    (∑ i, ∑ j, count D * (‖f i‖^2 * ‖f j‖^2 +
      if i=j then ‖f i‖^2 * energy f else 0)) = count D * 2 * energy f ^ 2 := by
  simp only [← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true, ← Finset.sum_mul]
  unfold energy
  ring

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.energy_nonneg
#print axioms Phase.Certification.Finite.cross_sum_le
#print axioms Phase.Certification.Finite.cross_sum_total

