import PaperAuditLabelProduct

/-!
# Orthogonality and variance of the scores at the other sites
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Independent

open Matrix _root_.Phase _root_.Phase.Stream
open _root_.Phase.Metrology (effects_psd)
open QuantumLearning.Reset.Labels
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

variable {ι n Λ Ω : Type} [Fintype ι] [Fintype Λ] [DecidableEq n]
  {V : Submodule ℝ (Mat n)} (s : ι → Source Λ V)

variable [DecidableEq ι]

theorem cross_score (i j : ι) :
    (∑ z : ι → Λ, law s z * (score s i z * score s j z)) =
      if i = j then (s i).K else 0 := by
  let f (k : ι) (a : Λ) :=
    (if k = i then (s i).score a else 1) * (if k = j then (s j).score a else 1)
  have he (z : ι → Λ) : score s i z * score s j z = ∏ k, f k (z k) := by
    simp only [f,Finset.prod_mul_distrib]
    simp [score]
  simp only [he,factor]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hx : ∑ a, (s i).p a * f i a = (s i).K := by
      simpa only [f,↓reduceIte,← sq] using (s i).second
    rw [hx]
    have hp : ∏ k ∈ Finset.univ.erase i, ∑ a, (s k).p a*f k a = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      simp only [f,ite_eq_right (Finset.ne_of_mem_erase hk),mul_one,Source.mass]
    rw [hp,mul_one]
  · have hx : ∑ a, (s i).p a * f i a = 0 := by
      simpa only [f,ite_eq_right h,↓reduceIte,mul_one] using (s i).zero_mean
    rw [ite_eq_right h,hx,zero_mul]

def predicted (A : Finset ι) (t : ι → ℝ) (z : ι → Λ) := ∑ j ∈ A, t j * score s j z

theorem square_mean (A : Finset ι) (t : ι → ℝ) :
    (∑ z : ι → Λ, law s z * predicted s A t z ^ 2) = ∑ j ∈ A, t j ^ 2 * (s j).K := by
  have he (z : ι → Λ) :
      law s z * predicted s A t z ^ 2 =
      ∑ i ∈ A, ∑ j ∈ A, t i * t j * (law s z * (score s i z * score s j z)) := by
    rw [predicted,sq,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,cross_score]
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [ite_eq_left rfl,sq]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),mul_zero]

end QuantumLearning.PaperAudit.Independent

#print axioms QuantumLearning.PaperAudit.Independent.cross_score
#print axioms QuantumLearning.PaperAudit.Independent.square_mean
