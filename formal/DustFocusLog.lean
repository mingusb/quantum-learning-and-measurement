import DustFocusCalculus

/-!
# The logarithmic derivative of the determinant in dimension two
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

variable {T t : ℝ} {J V K : ℝ → Mat} {B : Mat}

def rate (J V : ℝ → Mat) (s : ℝ) := V s * (J s)⁻¹

theorem log_rate (h : HasDerivAt J B t) (d : 0 < (J t).det) :
    HasDerivAt (fun u => Real.log (J u).det) (trace (B*(J t)⁻¹)) t := by
  have det : HasDerivAt (fun u => (J u).det)
      (B 0 0 * J t 1 1 + J t 0 0 * B 1 1 - (B 0 1 * J t 1 0 + J t 0 1 * B 1 0)) t := by
    simp_rw [Matrix.det_fin_two]
    exact ((entry_rate h 0 0).fun_mul (entry_rate h 1 1)).sub
      ((entry_rate h 0 1).fun_mul (entry_rate h 1 0))
  convert det.log d.ne' using 1
  simp [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.adjugate_fin_two,Matrix.trace,
    Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem cancelR {M : Mat} (h : 0 < M.det) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h.ne')

theorem cancelL {M : Mat} (h : 0 < M.det) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr h.ne')

theorem flow_rate (h : HasDerivAt J (V t) t)
    (hv : HasDerivAt V (B * J t) t) (d : 0 < (J t).det) :
    HasDerivAt (rate J V) (B - rate J V t * rate J V t) t := by
  have he := hv.fun_mul (inverse_rate h d)
  change HasDerivAt (fun s => V s * (J s)⁻¹) _ _
  convert he using 1 <;> try rfl
  unfold rate
  simp only [mul_assoc,cancelR d,mul_one,mul_neg,sub_eq_add_neg]

end QuantumLearning.Receiver.Grain.Focus

#print axioms QuantumLearning.Receiver.Grain.Focus.log_rate
#print axioms QuantumLearning.Receiver.Grain.Focus.cancelR
#print axioms QuantumLearning.Receiver.Grain.Focus.cancelL
#print axioms QuantumLearning.Receiver.Grain.Focus.flow_rate

