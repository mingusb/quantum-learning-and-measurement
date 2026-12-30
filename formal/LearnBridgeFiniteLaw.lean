import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite product integration with arbitrary point probabilities
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

structure Law (X : Type*) [Fintype X] where
  p : X → ℝ
  pos : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

variable {X Y E : Type*} [Fintype X] [Fintype Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Law
variable (P : Law X) (Q : Law Y)

def avg (f : X → ℝ) := ∑ x, P.p x * f x

def mix (f : X → E) := ∑ x, P.p x • f x

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : P.avg f ≤ P.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.pos x)

theorem avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : P.avg f = P.avg g :=
  congrArg _ (funext h)

theorem const (c : ℝ) : P.avg (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, P.total, one_mul]

theorem nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.avg f :=
  sum_nonneg fun x _ => mul_nonneg (P.pos x) (h x)

theorem upper {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : P.avg f ≤ c :=
  (P.mono h).trans_eq (P.const c)

theorem lower {f : X → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ P.avg f :=
  (P.const c).symm.le.trans (P.mono h)

theorem add (f g : X → ℝ) : P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (f g : X → ℝ) : P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem left (c : ℝ) (f : X → ℝ) :
    P.avg (fun x => c * f x) = c * P.avg f := by
  unfold avg
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem right (f : X → ℝ) (c : ℝ) :
    P.avg (fun x => f x * c) = P.avg f * c := by
  simp only [avg, ← mul_assoc, Finset.sum_mul]

theorem comm (f : X → Y → ℝ) :
    P.avg (fun x => Q.avg (f x)) = Q.avg (fun y => P.avg (fun x => f x y)) := by
  simp only [avg, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sum_avg {I : Type*} (S : Finset I) (f : X → I → ℝ) :
    P.avg (fun x => ∑ j ∈ S, f x j) = ∑ j ∈ S, P.avg (fun x => f x j) := by
  simp only [avg, Finset.mul_sum, sum_comm (s := univ) (t := S)]

theorem avg_square (f : X → ℝ) : P.avg f ^ 2 ≤ P.avg (fun x => f x ^ 2) := by
  have h := P.nonneg (f := fun x => f x ^ 2 - (2 * P.avg f) * f x + (P.avg f)^2)
    (fun x => by nlinarith only [sq_nonneg (f x - P.avg f)])
  rw [P.add, P.sub, P.left, P.const] at h
  linarith

theorem inner_mix (f : X → E) (v : E) :
    ⟪P.mix f,v⟫ = P.avg (fun x => ⟪f x,v⟫) := by
  simp only [mix, sum_inner, real_inner_smul_left, avg]

theorem mix_inner (v : E) (f : X → E) :
    ⟪v,P.mix f⟫ = P.avg (fun x => ⟪v,f x⟫) := by
  simp only [mix, inner_sum, real_inner_smul_right, avg]

theorem norm_mix (f : X → E) : ‖P.mix f‖ ^ 2 =
    P.avg (fun x => P.avg (fun y => ⟪f x,f y⟫)) := by
  rw [← real_inner_self_eq_norm_sq, P.inner_mix]
  simp_rw [P.mix_inner]

theorem mix_bound (f : X → E) : ‖P.mix f‖ ≤ P.avg (fun x => ‖f x‖) := by
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun x _ => by rw [norm_smul, Real.norm_of_nonneg (P.pos x)]

theorem avg_abs (f : X → ℝ) : |P.avg f| ≤ P.avg (fun x => |f x|) := by
  unfold avg
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (P.pos x)]

end Law

#print axioms Law.avg_square
#print axioms Law.norm_mix

end QuantumLearning.ProductTest
