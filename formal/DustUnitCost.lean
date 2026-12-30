import DustPolynomial
import DustCubic

/-!
# Area contribution of one weighted panel
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem axis_area (n : ℕ) (p a b c : ℤ) :
    (∫ s in (0:ℝ)..1, ((n:ℝ)-s)*(cubic p a b c s)^2) =
      (axisCost n p a b c:ℝ)/840 := by
  unfold axisCost
  rw [← cost_formula]
  unfold cubic
  push_cast
  rfl

theorem weighted_axis (n : ℕ) (p a b c : ℤ) :
    Continuous (fun s => ((n:ℝ)-s)*(cubic p a b c s)^2) := by unfold cubic; fun_prop

theorem panel_cost (n : ℕ) (z : Point) (p : Panel) :
    (∫ s in (0:ℝ)..1, ((n:ℝ)-s)*‖accumulated z p s‖^2) =
      (charge n z p:ℝ)/840 := by
  have he (s : ℝ) : ((n:ℝ)-s)*‖accumulated z p s‖^2 =
      ((n:ℝ)-s)*(cubic z.x p.a.x p.b.x p.c.x s)^2 +
        ((n:ℝ)-s)*(cubic z.y p.a.y p.b.y p.c.y s)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,accumulated]
    simp only [sq,mul_add]
  simp only [he]
  rw [intervalIntegral.integral_add
      ((weighted_axis _ _ _ _ _).intervalIntegrable _ _)
      ((weighted_axis _ _ _ _ _).intervalIntegrable _ _),axis_area,axis_area,charge]
  push_cast
  ring

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.axis_area
#print axioms QuantumLearning.Receiver.Grain.weighted_axis
#print axioms QuantumLearning.Receiver.Grain.panel_cost

