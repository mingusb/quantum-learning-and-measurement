import GateTetraUpper

/-!
# The analytic ceiling and a rational interval for the error
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def c : ℝ := Real.sqrt ((1-b^2)/3)
def right : ℝ := b+3*c
def wrong : ℝ := b-c
def optimum : ℝ := right^2/4

lemma c_sq : 3*c^2 = 1-b^2 := by
  rw [c,Real.sq_sqrt (by norm_num [b,a])]
  ring

lemma c_bounds : 496367873/1000000000 < c ∧ c < 496367874/1000000000 := by
  have hs := c_sq
  have hn : 0 ≤ c := Real.sqrt_nonneg _
  norm_num [b,a] at hs
  constructor <;> nlinarith

lemma weights : 0 < wrong ∧ wrong < right := by
  unfold wrong right
  obtain ⟨h₁,h₂⟩ := c_bounds
  norm_num [b,a]
  constructor <;> linarith

lemma balance : right^2 + 3*wrong^2 = 4 := by
  unfold right wrong
  linarith [c_sq]

lemma ideal : 8*b = right + 3*wrong + (4*optimum)/right + (4-4*optimum)/wrong := by
  have hx : 4*optimum = right^2 := by unfold optimum; ring
  have hy : 4-4*optimum = 3*wrong^2 := by linarith [balance]
  rw [hy,hx,sq, mul_div_cancel_right₀ _ (ne_of_gt (weights.1.trans weights.2)),
    sq,← mul_assoc,mul_div_cancel_right₀ _ (ne_of_gt weights.1)]
  unfold right wrong
  ring

theorem success_bound {F : Label → Mat Space} (hp : ∀ g, (F g).PosSemidef)
    (ho : Ordered (∑ j, F j)) : success F ≤ optimum := by
  have hw := weighted hp ho (weights.1.trans weights.2) weights.1
  have ha := ideal
  have hl : 0 < wrong⁻¹ - right⁻¹ := by
    simpa only [one_div] using sub_pos.mpr (one_div_lt_one_div_of_lt weights.1 weights.2)
  simp only [div_eq_mul_inv] at ha hw
  by_contra! hn
  linarith [mul_pos hl (sub_pos.mpr hn)]

theorem error_bounds : 15494/100000000 < 1-optimum ∧ 1-optimum < 15496/100000000 := by
  have hh := c_sq
  have ⟨h₁,h₂⟩ := c_bounds
  norm_num [optimum,right,b,a] at hh ⊢
  constructor <;> linarith

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.c_sq
#print axioms QuantumLearning.GateTetra.c_bounds
#print axioms QuantumLearning.GateTetra.weights
#print axioms QuantumLearning.GateTetra.balance
#print axioms QuantumLearning.GateTetra.ideal
#print axioms QuantumLearning.GateTetra.success_bound
#print axioms QuantumLearning.GateTetra.error_bounds

