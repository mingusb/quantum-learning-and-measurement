import DustFocusAdjoint

/-!
# An endpoint identity for log area, without interchanging integrals
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator
set_option maxRecDepth 4000
set_option maxHeartbeats 360000

variable {T t : ℝ} {S : Mat} {K L : ℝ → Mat} (p : Path T S K)

theorem trace_identity (a b h d : Mat) :
    trace a - trace (d+a) -
      trace ((a*h+h*a-1)*d + h*(b-a*d-d*a-d*d)) =
    trace (h*(d*d)) - trace (h*b) := by
  simp only [sub_mul,add_mul,mul_sub,one_mul,trace_add,trace_sub,mul_assoc]
  rw [trace_mul_comm a (h*d),mul_assoc h d a]
  ring

def tested (B : ℝ → Mat) (s : ℝ) := trace (H p s * B s)
variable (q : Path T S L)

def cost (s : ℝ) := tested p (fun u => D p q u * D p q u) s
def balance (s : ℝ) := areaLog p s-areaLog q s - trace (H p s * D p q s)

theorem tr_diff (h : t ∈ Ioo 0 T) :
    HasDerivAt (balance p q) (cost p q t - tested p (fun u => L u-K u) t) t := by
  have ht := Ioo_subset_Icc_self h
  have e := ((log_deriv p ht).fun_sub (log_deriv q ht)).fun_sub
    (tr_rate ((H_deriv p h).fun_mul (D_deriv p q ht)))
  have heq := trace_identity (C p t) (L t-K t) (H p t) (D p q t)
  rw [show D p q t+C p t = C q t from sub_add_cancel _ _] at heq
  rw [heq] at e
  exact e

theorem tested_cont (h : 0 ≤ T) {F : ℝ → Mat} (hc : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (tested p F) (Icc 0 T) :=
  (show Continuous (fun x : Mat => trace x) from continuous_id'.matrix_trace).comp_continuousOn
    ((H_cont p h).fun_mul hc)

theorem cost_cont (ht : 0 ≤ T) : ContinuousOn (cost p q) (Icc 0 T) :=
  tested_cont p ht ((D_cont p q).fun_mul (D_cont p q))

theorem balance_cont (ht : 0 ≤ T) : ContinuousOn (balance p q) (Icc 0 T) :=
  ((log_cont p).sub (log_cont q)).sub (tested_cont p ht (D_cont p q))

theorem log_difference (ht : 0 ≤ T) :
    areaLog p T - areaLog q T =
      (∫ s in (0:ℝ)..T, cost p q s) - ∫ s in (0:ℝ)..T, tested p (fun u => L u-K u) s := by
  have hi := (cost_cont p q ht).intervalIntegrable_of_Icc (μ := volume) ht
  have hj := (tested_cont p ht (q.smooth.fun_sub p.smooth)).intervalIntegrable_of_Icc
    (μ := volume) ht
  rw [← intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (balance_cont p q ht)
      (fun _ ht' => tr_diff p q ht') (hi.sub hj)]
  simp [balance,H_final,D_initial,areaLog,p.init,q.init]

end QuantumLearning.Receiver.Grain.Focus

#print axioms QuantumLearning.Receiver.Grain.Focus.trace_identity
#print axioms QuantumLearning.Receiver.Grain.Focus.tr_diff
#print axioms QuantumLearning.Receiver.Grain.Focus.tested_cont
#print axioms QuantumLearning.Receiver.Grain.Focus.cost_cont
#print axioms QuantumLearning.Receiver.Grain.Focus.balance_cont
#print axioms QuantumLearning.Receiver.Grain.Focus.log_difference

