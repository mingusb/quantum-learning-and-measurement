import ResetBridgeNoiseClipping

/-!
# The physical qubit preparations with opposite population imbalances
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Encoder
variable {b c s : ℝ}


def ground (b : ℝ) := √((1+b)/2)
def excited (b : ℝ) := √((1-b)/2)
def left (b : ℝ) : Q → ℂ := ![ground b,excited b]
def right (b : ℝ) : Q → ℂ := ![excited b,ground b]

theorem ground_sq (hb : b ∈ Set.Icc (0:ℝ) 1) : ground b^2 = (1+b)/2 :=
  Real.sq_sqrt (by linarith only [hb.1])

theorem excited_sq (hb : b ∈ Set.Icc (0:ℝ) 1) : excited b^2 = (1-b)/2 :=
  Real.sq_sqrt (by linarith only [hb.2])

theorem populations (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ‖left b 1‖^2 = (1-b)/2 ∧ ‖right b 1‖^2 = (1+b)/2 := by
  simp [left,right,Complex.norm_real,Real.norm_eq_abs,ground_sq hb,excited_sq hb]

theorem nonnegative (b : ℝ) (i : Q) :
    0 ≤ left b i ∧ 0 ≤ right b i := by
  have hg : 0 ≤ ground b := Real.sqrt_nonneg _
  have he : 0 ≤ excited b := Real.sqrt_nonneg _
  fin_cases i <;> simp [left,right,Complex.zero_le_real,hg,he]

theorem normalized (hb : b ∈ Set.Icc (0:ℝ) 1) :
    star (left b) ⬝ᵥ left b = 1 ∧ star (right b) ⬝ᵥ right b = 1 := by
  have h : ground b ^ 2 + excited b ^ 2 = 1 := by rw [ground_sq hb,excited_sq hb];ring
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  simp [dotProduct,Fin.sum_univ_two,left,right,← sq,hc]
  rw [add_comm,hc]

theorem basis_inputs : left 1 = ![1,0] ∧ right 1 = ![0,1] := by
  norm_num [left,right,ground,excited]

theorem short_inputs (hv : Valid v) (hm : 0 < m) (hq : m*loss v ≤ 1) :
    left (strength m v) = ![1,0] ∧ right (strength m v) = ![0,1] := by
  have hu : useLoss m v = loss v :=
    min_eq_left ((le_div_iff₀ (by positivity : 0 < (m:ℝ))).mpr ((mul_comm _ _).trans_le hq))
  rw [strength_one hv hm hu]
  exact basis_inputs

end Encoder
end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.Encoder.populations
#print axioms QuantumLearning.GuardedPhase.Visibility.Encoder.nonnegative
#print axioms QuantumLearning.GuardedPhase.Visibility.Encoder.normalized
#print axioms QuantumLearning.GuardedPhase.Visibility.Encoder.short_inputs
