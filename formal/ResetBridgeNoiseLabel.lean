import ResetBridgeNoiseGates

/-!
# The two-label simulation and its Fisher information
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}


open QuantumLearning.Reset.Labels

def amplitude (v : ℝ) := √(1-v^2)

theorem amplitude_sq (hv : v^2 ≤ 1) : amplitude v ^ 2 = 1-v^2 :=
  Real.sq_sqrt (sub_nonneg.mpr hv)

theorem on_circle (hv : v^2 ≤ 1) : v^2 + amplitude v ^ 2 = 1 := by
  rw [amplitude_sq hv]
  ring

theorem amplitude_pos (hv : Valid v) : 0 < amplitude v :=
  Real.sqrt_pos.mpr (Fringe.positive hv)

theorem valid_sq (hv : Valid v) : v^2 ≤ 1 := sub_nonneg.mp (Fringe.positive hv).le

def hidden (hv : Valid v) : Source Bool channelSpace where
  p _ := 1/2
  d i := if i then v/(2*amplitude v) else -(v/(2*amplitude v))
  Z i := output v (if i then amplitude v else -amplitude v)
  positive _ := by norm_num
  mass := by norm_num
  centered := by simp
  valid i := by
    apply output_valid
    cases i <;> simpa using on_circle (valid_sq hv)

theorem hidden_nominal (hv : Valid v) : (hidden hv).X = channel v := by
  have h := on_circle (valid_sq hv)
  have h' : v^2 + (-amplitude v)^2 = 1 := by rw [neg_sq,h]
  simp only [Source.X,hidden,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,
    output_eq h,output_eq h']
  module

theorem derivative_one (v : ℝ) : v • phaseDerivative 1 = phaseDerivative v := by
  rw [phaseDerivative,phaseDerivative,← scaled_smul,direction_scale]

theorem hidden_derivative (hv : Valid v) : (hidden hv).D = phaseDerivative v := by
  have h := on_circle (valid_sq hv)
  have h' : v^2 + (-amplitude v)^2 = 1 := by rw [neg_sq,h]
  simp only [Source.D,hidden,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,
    output_eq h,output_eq h']
  have he : v/(2*amplitude v) * amplitude v = v/2 := by
    have := amplitude_pos hv
    field_simp
  rw [← derivative_one v]
  simp only [smul_add,neg_smul,smul_neg,smul_smul,neg_mul,he]
  module

theorem hidden_information (hv : Valid v) :
    (hidden hv).K = v^2 / (1-v^2) := by
  simp only [Source.K,hidden,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,
    neg_sq,div_pow,mul_pow,amplitude_sq (valid_sq hv)]
  have := Fringe.positive hv
  field_simp
  ring

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.hidden_nominal
#print axioms QuantumLearning.GuardedPhase.Visibility.hidden_derivative
#print axioms QuantumLearning.GuardedPhase.Visibility.hidden_information
