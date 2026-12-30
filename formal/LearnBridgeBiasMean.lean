import LearnBridgeBiasGuard
import LearnBridgeFiniteLaw

/-!
# Centering the linear differential under finite experimental laws
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Wick.Inverse
variable {a b c z y E O U V : ℂ}
open ProductTest
variable {X : Type} [Fintype X] {L : Law X} {f g : X → ℂ}
    {u v : ℝ}

theorem avg_product (L : Law X) (f g : X → ℝ) :
    L.avg (fun x => f x * g x) ^ 2 ≤ L.avg (fun x => f x ^ 2) * L.avg (fun x => g x ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => √(L.p x) * f x)
    (fun x => √(L.p x) * g x)
  have he (x : X) : √(L.p x) * f x * (√(L.p x) * g x) = L.p x * (f x * g x) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (L.pos x)]
  simpa only [Law.avg,he,mul_pow,fun x => Real.sq_sqrt (L.pos x)] using h

theorem mix_const (L : Law X) (a : ℂ) : L.mix (fun _ => a) = a := by
  rw [Law.mix,← sum_smul,L.total,one_smul]

theorem mix_sub (L : Law X) (f g : X → ℂ) :
    L.mix (fun x => f x - g x) = L.mix f - L.mix g := by simp only [Law.mix,smul_sub,sum_sub_distrib]

theorem mix_add (L : Law X) (f g : X → ℂ) :
    L.mix (fun x => f x + g x) = L.mix f + L.mix g := by simp only [Law.mix,smul_add,sum_add_distrib]

theorem mix_left (L : Law X) (a : ℂ) (f : X → ℂ) :
    L.mix (fun x => a * f x) = a * L.mix f := by simp only [Law.mix,mul_sum,mul_smul_comm]

theorem mix_right (L : Law X) (a : ℂ) (f : X → ℂ) :
    L.mix (fun x => f x * a) = L.mix f * a := by simp only [Law.mix,sum_mul,smul_mul_assoc]

theorem mix_div (L : Law X) (a : ℂ) (f : X → ℂ) :
    L.mix (fun x => f x / a) = L.mix f / a := by simp only [div_eq_mul_inv,mix_right]

theorem mix_ofReal (L : Law X) (f : X → ℝ) :
    L.mix (fun x => (f x : ℂ)) = (L.avg f : ℂ) := by
  simp only [Law.mix,Law.avg,Complex.ofReal_sum,Complex.ofReal_mul,Complex.real_smul]

theorem mix_differential (L : Law X) (E O : ℂ) (f g : X → ℂ) :
    L.mix (fun x => differential E O (f x) (g x)) = differential E O (L.mix f) (L.mix g) := by
  simp only [differential,mix_left,mix_sub,mix_div]

#print axioms avg_product
#print axioms mix_differential

end Wick.Inverse
end QuantumLearning.Stationary
