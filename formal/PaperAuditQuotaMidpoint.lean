import GateTetraChance

/-!
# The variance of the midpoint ranks of a discrete distribution
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

/-- Midpoint of the interval of mass occupied by an error count. -/
def mark (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∑ j ∈ range i, p j) + p i / 2 - 1 / 2

variable {N : ℕ} {p : ℕ → ℝ}

theorem mark_mean (hp : ∑ i ∈ range N, p i = 1) :
    (∑ i ∈ range N, p i * mark p i) = 0 := by
  let F (j : ℕ) := ((∑ i ∈ range j, p i) - 1/2)^2 / 2
  have h (i : ℕ) : p i * mark p i = F (i + 1) - F i := by
    simp only [mark, F, sum_range_succ]
    ring
  simp_rw [h]
  rw [sum_range_sub]
  norm_num [F, hp]

theorem mark_identity (hp : ∑ i ∈ range N, p i = 1) :
    (∑ i ∈ range N, (12 * p i * mark p i ^ 2 + p i ^ 3)) = 1 := by
  let F (j : ℕ) := 4 * ((∑ i ∈ range j, p i) - 1/2)^3
  have h (i : ℕ) : 12 * p i * mark p i ^ 2 + p i ^ 3 = F (i + 1) - F i := by
    simp only [mark, F, sum_range_succ]
    ring
  simp_rw [h]
  rw [sum_range_sub]
  norm_num [F, hp]

theorem spread (hp : ∑ i ∈ range N, p i = 1) (f : ℕ → ℝ) :
    (∑ i ∈ range N, ∑ j ∈ range N, p i * (p j * (f i - f j)^2)) =
      2 * ((∑ i ∈ range N, p i * f i ^ 2) - (∑ i ∈ range N, p i * f i) ^ 2) := by
  have h (i j : ℕ) : p i * (p j * (f i - f j)^2) =
      p i * f i ^ 2 * p j - 2 * (p i * f i) * (p j * f j) + p i * (p j * f j ^ 2) := by
    ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp, mul_one,
    ← sum_mul, one_mul]
  ring

#print axioms mark_mean
#print axioms mark_identity
#print axioms spread
end QuantumLearning.PaperAudit.Quota
