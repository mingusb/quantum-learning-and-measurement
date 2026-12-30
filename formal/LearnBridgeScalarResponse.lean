import LearnBridgeSimplexVolume
import LearnBridgeOperationalRate

/-!
# Ordered Dyson responses to arbitrary bounded measurable accessible coefficients
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {M : Bath E a} {N : Bath F a} {K : Letters q} {J : Letters p}
variable {m : ℕ}

structure Weight where
  eval : ∀ {q p : ℕ}, Letters q → Letters p → Times q × Times p → ℂ
  measurable : ∀ {q p} (K : Letters q) (J : Letters p), Measurable (eval K J)
  bounded : ∀ {q p} (K : Letters q) (J : Letters p) x, ‖eval K J x‖ ≤ 1

namespace Weight

def term (W : Weight) (T : ℝ) (M : Bath E a) (K : Letters q) (J : Letters p) :=
  ∫ x in simplex T q ×ˢ simplex T p, M.moment K J x * W.eval K J x

def entries (W : Weight) (T : ℝ) (M : Bath E a) (q p : ℕ) :=
  ∑ K : Letters q, ∑ J : Letters p, W.term T M K J

def layer (W : Weight) (T : ℝ) (M : Bath E a) (n : ℕ) :=
  ∑ q ∈ range (n+1), W.entries T M q (n-q)

def response (W : Weight) (T : ℝ) (M : Bath E a) :=
  ∑' n, W.layer T M n

variable (W : Weight)

theorem term_pointwise (ha : 0 ≤ a) (M : Bath E a) (K : Letters q) (J : Letters p)
    (x : Times q × Times p) :
    ‖M.moment K J x * W.eval K J x‖ ≤ a^(q+p) := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (W.bounded K J x)).trans (M.moment_norm K J ha x)

theorem term_integrable (ha : 0 < a) (M : Bath E a) (K : Letters q) (J : Letters p) (T : ℝ) :
    IntegrableOn (fun x => M.moment K J x * W.eval K J x)
      (simplex T q ×ˢ simplex T p) volume := by
  have hi : IntegrableOn (fun _ => a^(q+p)) (simplex T q ×ˢ simplex T p) volume :=
    integrableOn_const (double_finite T q p)
  exact hi.mono' ((M.moment_measurable K J ha).mul (W.measurable K J)).aestronglyMeasurable
    (Filter.Eventually.of_forall (W.term_pointwise ha.le M K J))

theorem term_bound (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a)
    (K : Letters q) (J : Letters p) :
    ‖W.term T M K J‖ ≤ (a*T)^(q+p) / ((q.factorial : ℝ) * p.factorial) := by
  have hh : IntegrableOn (fun _ => a^(q+p)) (simplex T q ×ˢ simplex T p) volume :=
    integrableOn_const (double_finite T q p)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (W.term_integrable ha M K J T).norm hh (W.term_pointwise ha.le M K J)).trans ?_)
  rw [setIntegral_const, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (double_volume hT q p) (by positivity)).trans_eq
    (by rw [mul_pow, pow_add T]; ring)

theorem moment_integrable (ha : 0 < a) (M : Bath E a) (K : Letters q) (J : Letters p)
    (T : ℝ) : IntegrableOn (M.moment K J) (simplex T q ×ˢ simplex T p) volume := by
  have hi : IntegrableOn (fun _ => a^(q+p)) (simplex T q ×ˢ simplex T p) volume :=
    integrableOn_const (double_finite T q p)
  exact hi.mono' (M.moment_measurable K J ha).aestronglyMeasurable
    (Filter.Eventually.of_forall (M.moment_norm K J ha.le))

theorem term_difference (ha : 0 < a) (M : Bath E a) (N : Bath F a)
    (K : Letters q) (J : Letters p) (T : ℝ) :
    ‖W.term T M K J - W.term T N K J‖ ≤ gap T M N K J := by
  rw [term, term, ← integral_sub (W.term_integrable ha M K J T)
    (W.term_integrable ha N K J T)]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (((moment_integrable ha M K J T).sub (moment_integrable ha N K J T)).norm) ?_)
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only [Pi.sub_apply]
  rw [← sub_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (W.bounded K J x)

end Weight

#print axioms Weight.term_bound
#print axioms Weight.term_difference

end QuantumLearning.Control
