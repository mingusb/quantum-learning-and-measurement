import ReceiverTicket
import ReceiverFifty

/-!
# One additive upper bound covers all middle blocks
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

variable {ι : Type} [Fintype ι] {b : ι → ℝ}

omit [Fintype ι] in
theorem partial_cost (hb : b ∈ cube ι) (s : Finset ι) (k : ℕ) :
    (k:ℝ) + ∑ i ∈ s, b i ^ 2 ≤
      92/5 * (1+costRatio)^k * ∏ i ∈ s, (1+costRatio*b i^2) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using linear_cost k
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have h0 : 0 ≤ 1 - b i ^ 2 := sub_nonneg.mpr (by
      nlinarith only [(hb i).1,(hb i).2])
    have h := add_le_add (mul_le_mul_of_nonneg_left (ih k) h0)
      (mul_le_mul_of_nonneg_left (ih (k+1)) (sq_nonneg (b i)))
    rw [Nat.cast_add_one,pow_succ (1+costRatio) k] at h
    linarith only [h]

theorem response_energy (x : ι → ℝ) (hb : b ∈ cube ι) :
    response x (fun _ => costRatio) b ^ 2 ≤ 92/5 * ∑ i, x i ^ 2 := by
  rw [response,div_pow,div_le_iff₀ (pow_pos (normalizer_pos (fun _ => costRatio_pos) b) 2),
    normalizer_sq (fun _ => costRatio_pos)]
  apply le_trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x b)
  have he := partial_cost hb Finset.univ 0
  rw [Nat.cast_zero,zero_add,pow_zero,mul_one] at he
  rw [mul_comm (92/5:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left he (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def squareSum (ds : List ℕ) := (ds.map (fun d => d^2)).sum

theorem squareSum_append (ds es : List ℕ) :
    squareSum (ds ++ es) = squareSum ds + squareSum es := by
  simp [squareSum]

theorem middle_bound (ds : List ℕ) :
    PriceBound ds (92/5 * squareSum ds) := by
  intro n d hd b hb
  subst ds
  rw [squareSum,List.map_ofFn,List.sum_ofFn,Nat.cast_sum]
  simp only [Function.comp_apply,Nat.cast_pow]
  exact response_energy _ hb

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.partial_cost
#print axioms QuantumLearning.Receiver.response_energy
#print axioms QuantumLearning.Receiver.squareSum_append
#print axioms QuantumLearning.Receiver.middle_bound

