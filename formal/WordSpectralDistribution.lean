import WordSpectralHull

/-!
# A finite random eigenbasis label attains the cosine
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open Real
variable {ι : Type} {n : ι → Type} {e : ∀ i, n i → ℂ} {I : Finset ι} {i : ι}

variable [DecidableEq ι] [∀ i, Nonempty (n i)]

lemma cosine_mem {S : Set ℂ} {x : ℝ} (hs : Convex ℝ S) (h : boundedPair S x) :
    ((cos (min (π/2) x) : ℝ) : ℂ) ∈ S := by
  unfold boundedPair at h
  split at h <;> rename_i hk
  · rw [min_eq_right hk.le]
    exact average hs h.1 h.2
  rw [min_eq_left (le_of_not_gt hk),Real.cos_pi_div_two,Complex.ofReal_zero]
  exact h

theorem distribution {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (he : ∀ i, boundedPair (convexHull ℝ (Set.range (e i))) (b i)) :
    ∃ (D : Type) (_ : Fintype D) (p : D → ℝ) (x : D → ∀ i, n i),
      (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
      ∑ k, (p k : ℂ) * ∏ i ∈ I, e i (x k i) = (cos (min (π/2) (∑ i ∈ I, b i)) : ℂ) := by
  have hm := cosine_mem (convex_convexHull ℝ _) (hull_sum (I:=I) hb he)
  obtain ⟨D,d,p,z,hp,ho,hz,hv⟩ := mem_convexHull_iff_exists_fintype.mp hm
  choose x hx using hz
  refine ⟨D,d,p,x,hp,ho,?_⟩
  rw [← hv]
  exact Finset.sum_congr rfl fun k _ => by rw [← hx k,Complex.real_smul]

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.cosine_mem
#print axioms QuantumLearning.WordSpectral.distribution

