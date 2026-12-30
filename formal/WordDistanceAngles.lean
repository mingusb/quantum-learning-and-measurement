import WordFamilyTen
import WordBinaryNetwork

/-!
# Imaginary part of a product in the right half plane
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


variable {ι : Type} {z : ι → ℂ} {m : ℝ}

theorem product_lower (I : Finset ι) (hm : 0 ≤ m)
    (hi : ∀ i, 0 ≤ (z i).im) (hr : ∀ i, (z i).re ≤ 1)
    (hp : ∀ J : Finset ι, m ≤ (∏ i ∈ J, z i).re) :
    (∏ i ∈ I, z i).re * ∑ i ∈ I, (z i).im ≤ (∏ i ∈ I, z i).im := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hn ih =>
    have hr0 := hm.trans (hp I)
    have hi0 := (mul_nonneg hr0 (Finset.sum_nonneg (fun j _ => hi j))).trans ih
    have hn0 := hm.trans (hp {i})
    simp only [Finset.prod_singleton] at hn0
    have he : (z i * ∏ j ∈ I, z j).re ≤ (∏ j ∈ I, z j).re * (z i).re := by
      rw [Complex.mul_re, mul_comm (z i).re]
      exact sub_le_self _ (mul_nonneg (hi i) hi0)
    have h1 := he.trans (mul_le_of_le_one_right hr0 (hr i))
    rw [Finset.prod_insert hn, Finset.sum_insert hn, mul_add, Complex.mul_im, add_comm _ ((z i).im * _)]
    apply add_le_add
    · rw [mul_comm (z i).im]; exact mul_le_mul_of_nonneg_right h1 (hi i)
    · refine (mul_le_mul_of_nonneg_right he (Finset.sum_nonneg (fun j _ => hi j))).trans ?_
      rw [mul_comm _ (z i).re, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hn0

theorem product_lower_all [Fintype ι] (hm : 0 ≤ m)
    (hi : ∀ i, 0 ≤ (z i).im) (hr : ∀ i, (z i).re ≤ 1)
    (hp : ∀ J : Finset ι, m ≤ (∏ i ∈ J, z i).re) :
    m * ∑ i, (z i).im ≤ (∏ i, z i).im :=
  (mul_le_mul_of_nonneg_right (hp _) (Finset.sum_nonneg (fun j _ => hi j))).trans
    (product_lower _ hm hi hr hp)

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.product_lower
#print axioms QuantumLearning.WordDistance.product_lower_all

