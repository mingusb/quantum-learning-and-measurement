import ReceiverMoments
import Mathlib.Algebra.BigOperators.Field

/-!
# Weighted variance and derivative bounds at one finite branching measurement
-/

noncomputable section
namespace QuantumLearning.Receiver

variable {Ω : Type} [Fintype Ω] {p a u v : Ω → ℝ}

theorem sum_sq (hu : ∀ y, 0 ≤ u y) (hv : ∀ y, 0 ≤ v y)
    (ha : ∀ y, (a y)^2 ≤ u y * v y) :
    (∑ y, a y)^2 ≤ (∑ y, u y)*(∑ y, v y) := by
  classical
  have h (s : Finset Ω) : (∑ y ∈ s, a y)^2 ≤ (∑ y ∈ s, u y)*(∑ y ∈ s, v y) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
      exact combine (hu i) (Finset.sum_nonneg (fun j _ => hu j)) (hv i)
        (Finset.sum_nonneg (fun j _ => hv j)) (ha i) ih
  exact h Finset.univ

def betweenVar (p m : Ω → ℝ) := ∑ y, p y * (m y - ∑ z, p z * m z)^2
def withinVar (p m s : Ω → ℝ) := ∑ y, p y * (s y - (m y)^2)

theorem split_variance (h : ∑ y, p y = 1) (m s : Ω → ℝ) :
    betweenVar p m + withinVar p m s =
      ∑ y, p y*s y - (∑ y, p y*m y)^2 := by
  let μ := ∑ y, p y*m y
  have he : betweenVar p m + withinVar p m s =
      ∑ y, (p y*s y - p y*m y*(2*μ) + p y*μ^2) := by
    rw [betweenVar,withinVar,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp [μ]
    ring
  rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,h]
  dsimp [μ]
  ring

theorem branch_info {q : ℝ} (hq : 0 ≤ q) (hp : ∀ y, 0 ≤ p y) (hu : ∑ y, u y = 0)
    (hv : ∀ y, 0 ≤ v y) (hs : ∑ y, v y = 1)
    (ha : ∀ y, u y ^ 2 ≤ p y * (q * v y)) (m : Ω → ℝ) :
    (∑ y, u y*m y)^2 ≤ betweenVar p m * q := by
  let μ := ∑ y, p y*m y
  have hb : (∑ y, u y*(m y-μ))^2 ≤ betweenVar p m * ∑ y, q*v y := by
    apply sum_sq (u := fun y => p y * (m y-μ)^2)
      (fun y => mul_nonneg (hp y) (sq_nonneg _)) (fun y => mul_nonneg hq (hv y))
    intro y
    rw [mul_pow,mul_right_comm (p y)]
    exact mul_le_mul_of_nonneg_right (ha y) (sq_nonneg _)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hu,zero_mul,sub_zero,
    ← Finset.mul_sum,hs,mul_one] at hb
  exact hb

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.sum_sq
#print axioms QuantumLearning.Receiver.split_variance
#print axioms QuantumLearning.Receiver.branch_info

