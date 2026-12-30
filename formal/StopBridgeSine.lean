import StopBridgeSide

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Sine
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a : E →L[ℝ] ℝ)

def Q (y : Bool) (x : E) := (1 + (if y then 1 else -1) * Real.sin (a x)) / 2
def D (y : Bool) := ((if y then 1 else -1) / 2 : ℝ) • a

theorem derivative (y : Bool) (v : E) : HasDerivAt (line v (Q a y)) (D a y v) 0 := by
  have ht := (((((hasDerivAt_id' (0 : ℝ)).mul_const (a v)).sin).const_mul
    (if y then (1 : ℝ) else -1)).const_add 1).div_const 2
  simp only [zero_mul,one_mul,Real.cos_zero] at ht
  have he : line v (Q a y) =
      fun t : ℝ => (1 + (if y then 1 else -1) * Real.sin (t * a v)) / 2 := by
    ext t
    simp only [line,Q,map_smul,smul_eq_mul]
  rw [he]
  exact ht.congr_deriv (by change _ = ((if y then 1 else -1)/2) * a v; ring)

theorem law : Law (Q a) := by
  constructor
  · intro v
    refine ⟨fun y t => ?_,fun y => (derivative a y v).differentiableAt⟩
    change 0 ≤ Q a y (t • v)
    cases y <;> simp only [Q, Bool.false_eq_true, ite_false, ite_true] <;>
      linarith [Real.neg_one_le_sin (a (t • v)), Real.sin_le_one (a (t • v))]
  · intro x
    simp [Q]
    ring

def reference : Reference E Bool where
  Q := Q a
  D := D a
  law := law a
  slope := derivative a

theorem info (v : E) : (reference a).info v = a v ^ 2 := by
  rw [Reference.info,Reference.form,Fintype.sum_bool]
  change ((1 : ℝ)/2 * a v) * (1/2 * a v) / Q a true 0 +
    ((-1 : ℝ)/2 * a v) * (-1/2 * a v) / Q a false 0 = _
  simp [Q]
  ring

theorem blind {a : (ℝ × E) →L[ℝ] ℝ} (ha : a (1,0) = 0) : (reference a).Blind := by
  intro y
  change ((if y then 1 else -1) / 2 : ℝ) * a (1,0) = 0
  rw [ha,mul_zero]

#print axioms derivative
#print axioms law
#print axioms info
#print axioms blind
end Sine
end QuantumLearning.StopBridge
