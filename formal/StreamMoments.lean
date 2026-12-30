import StreamBase

/-!
# Scores on a dependent product of finite record sets

Each record set and each marginal weight can be different. A single
marginal computation also works for signed factors, so it kills every
off-diagonal score moment as soon as one of the two scores is centered.
-/

noncomputable section
namespace Phase.Stream

open Phase.Metrology (score_term)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type}

def recordWeight (p : ∀ i, Ω i → ℝ) (y : ∀ i, Ω i) := ∏ i, p i (y i)
def recordScore (s : ∀ i, Ω i → ℝ) (y : ∀ i, Ω i) := ∑ i, s i (y i)

lemma weight_update (p : ∀ i, Ω i → ℝ) (i : ι) (g : Ω i → ℝ) (y : ∀ i, Ω i) :
    recordWeight (Function.update p i (fun a => p i a * g a)) y =
      recordWeight p y * g (y i) := by
  unfold recordWeight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ (fun j => p j (y j)) (Finset.mem_univ i),
    Function.update_self, mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

variable [∀ i, Fintype (Ω i)]

lemma record_marginal (p : ∀ i, Ω i → ℝ) (i : ι) (g : Ω i → ℝ) :
    ∑ y, recordWeight p y * g (y i) =
      (∑ a, p i a * g a) * ∏ j ∈ Finset.univ.erase i, ∑ a, p j a := by
  simp_rw [← weight_update p i g, recordWeight]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma record_cross (p s : ∀ i, Ω i → ℝ) (hs : ∀ i, ∑ a, p i a * s i a = 0)
    {i j : ι} (hne : j ≠ i) :
    ∑ y, recordWeight p y * s i (y i) * s j (y j) = 0 := by
  simp_rw [← weight_update p i (s i)]
  rw [record_marginal, Function.update_of_ne hne, hs, zero_mul]

/-- The information of a full independent record is the sum of the individual
second moments when each local score is centered. -/
theorem record_information (p s : ∀ i, Ω i → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (hs : ∀ i, ∑ a, p i a * s i a = 0) :
    (∑ y, (recordWeight p y * recordScore s y) ^ 2 / recordWeight p y) =
      ∑ i, ∑ a, p i a * s i a ^ 2 := by
  have he (y : ∀ i, Ω i) : recordWeight p y * recordScore s y ^ 2 =
      ∑ i, ∑ j, recordWeight p y * s i (y i) * s j (y j) := by
    rw [recordScore, pow_two, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, mul_assoc]
  simp only [score_term, he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ h => record_cross p s hs h)]
  simp only [mul_assoc, ← pow_two]
  rw [record_marginal p i (fun a => s i a ^ 2)]
  simp only [hp, Finset.prod_const_one, mul_one]

#print axioms record_marginal
#print axioms record_cross
#print axioms record_information

end Phase.Stream
