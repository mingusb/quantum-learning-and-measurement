import ResetBridgePriorMGF
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}

open Real

omit [DecidableEq κ]
theorem root_cont (h : ℝ) : Continuous (root (κ := κ) h) := by
  apply continuous_finsetProd
  exact fun i _ => (wave_smooth h).continuous.comp (continuous_apply i)

def envelope (s b : ℝ) (a x : κ → ℝ) :=
  (exp (s * ∑ i, a i * x i) + exp (-s * ∑ i, a i * x i)) / exp (s*b)

theorem envelope_cont (s b : ℝ) (a : κ → ℝ) : Continuous (envelope s b a) := by
  unfold envelope
  fun_prop

theorem envelope_nonneg (s b : ℝ) (a x : κ → ℝ) : 0 ≤ envelope s b a x := by
  unfold envelope
  positivity

theorem envelope_one {s b : ℝ} (hs : 0 ≤ s) (a x : κ → ℝ)
    (hx : b ≤ |∑ i, a i * x i|) : 1 ≤ envelope s b a x := by
  unfold envelope
  rw [one_le_div (exp_pos _)]
  rcases le_abs.mp hx with he | he
  · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hs)).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  · rw [neg_mul, ← mul_neg]
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hs)).trans
      (le_add_of_nonneg_left (exp_pos _).le)

theorem envelope_mgf (hh : 0 < h) {s b : ℝ} (a : κ → ℝ) (ha : ∑ i, a i ^ 2 ≤ 1) :
    (∫ x in box κ h, root h x ^ 2 * envelope s b a x) ≤
      2 * exp ((s*h)^2/2-s*b) := by
  have hi (r : ℝ) : IntegrableOn
      (fun x => root h x ^ 2 * exp (r * ∑ i, a i * x i)) (box κ h) := by
    have hc : Continuous (fun x => root h x ^ 2 * exp (r * ∑ i, a i * x i)) :=
      ((root_cont h).pow 2).mul (by fun_prop)
    exact hc.continuousOn.integrableOn_Icc
  simp only [envelope, ← mul_div_assoc, mul_add]
  rw [integral_div, integral_add (hi s) (hi (-s)), exp_sub, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (exp_pos _).le
  have hn := linear_mgf hh (-s) a ha
  rw [neg_mul,neg_sq] at hn
  rw [two_mul]
  exact add_le_add (linear_mgf hh s a ha) hn

def tilt (n : ℕ) (h : ℝ) := 6 * √n / h
def threshold (n : ℕ) (h : ℝ) := 6 * h * √n

theorem tail (hh : 0 < h) (a : κ → ℝ) (ha : ∑ i, a i ^ 2 ≤ 1) (n : ℕ) :
    (∫ x in box κ h, root h x ^ 2 * envelope (tilt n h) (threshold n h) a x) ≤
      2 * exp (-18 * n) := by
  refine (envelope_mgf hh a ha).trans_eq ?_
  congr 2
  unfold tilt threshold
  field_simp
  ring_nf
  rw [sq_sqrt (by positivity)]
end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.envelope_one
#print axioms QuantumLearning.Reset.CosinePrior.envelope_mgf
#print axioms QuantumLearning.Reset.CosinePrior.tail
