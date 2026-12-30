import WordSpectralMix

/-!
# The convex hull for a product of spectra
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open Real
variable {ι : Type} {n : ι → Type} {e : ∀ i, n i → ℂ} {I : Finset ι} {i : ι}

lemma hullProduct {S T R : Set ℂ} (hc : Convex ℝ R)
    (h : ∀ a ∈ S, ∀ b ∈ T, a*b ∈ R) :
    ∀ a ∈ convexHull ℝ S, ∀ b ∈ convexHull ℝ T, a*b ∈ R := by
  intro a ha b hb
  apply convexHull_min _ (hc.linear_preimage (LinearMap.mul ℝ ℂ a)) hb
  intro d hd
  change a*d ∈ R
  rw [mul_comm]
  apply convexHull_min _ (hc.linear_preimage (LinearMap.mul ℝ ℂ d)) ha
  intro c hh
  change d*c ∈ R
  rw [mul_comm]
  exact h c hh d hd

def support (e : ∀ i, n i → ℂ) (I : Finset ι) : Set ℂ :=
  convexHull ℝ (Set.range fun x : ∀ i, n i => ∏ i ∈ I, e i (x i))

variable [DecidableEq ι]

lemma insert_product (hi : i ∉ I) :
    ∀ a ∈ convexHull ℝ (Set.range (e i)), ∀ b ∈ support e I, a*b ∈ support e (insert i I) := by
  apply hullProduct (convex_convexHull ℝ _)
  rintro _ ⟨j,rfl⟩ _ ⟨x,rfl⟩
  apply subset_convexHull ℝ _
  refine ⟨Function.update x i j,?_⟩
  dsimp only
  rw [Finset.prod_insert hi,Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (show k ≠ i from fun h => hi (h ▸ hk))]

variable [∀ i, Nonempty (n i)]

omit [DecidableEq ι] in
lemma support_nonempty : (support e I).Nonempty :=
  (Set.range_nonempty _).mono (subset_convexHull ℝ _)

theorem hull_sum {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (he : ∀ i, boundedPair (convexHull ℝ (Set.range (e i))) (b i)) :
    boundedPair (support e I) (∑ i ∈ I, b i) := by
  induction I using Finset.induction_on with
  | empty =>
    have hm : (1:ℂ) ∈ support e ∅ :=
      subset_convexHull ℝ _ ⟨Classical.arbitrary _,Finset.prod_empty⟩
    simpa only [Finset.sum_empty,boundedPair,ite_eq_left Real.pi_div_two_pos,neg_zero,phase_zero,and_self] using hm
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact combine (convex_convexHull ℝ _) ((range_nonempty _).mono (subset_convexHull ℝ _))
      support_nonempty (insert_product hi) (hb i) (Finset.sum_nonneg fun i _ => hb i) (he i) ih

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.hullProduct
#print axioms QuantumLearning.WordSpectral.insert_product
#print axioms QuantumLearning.WordSpectral.support_nonempty
#print axioms QuantumLearning.WordSpectral.hull_sum

