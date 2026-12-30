import WordSpectralTwo

/-!
# The centered arc recovers the distance to the convex hull
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase
open Real
variable {n : Type} [Fintype n] [DecidableEq n] {U V W Q A B : Mat n}


theorem Pair.nearest (P : Pair U V) :
    IsLeast (norm '' (convexHull ℝ (Set.range P.e))) (cos P.b) := by
  have hc := cosine_mem (convex_convexHull ℝ _) P.boundary
  rw [min_eq_right P.le] at hc
  have hn : 0 ≤ cos P.b := Real.cos_nonneg_of_mem_Icc
    ⟨(by linarith [pi_pos] : -(π/2) ≤ (0:ℝ)).trans P.pos,P.le⟩
  refine ⟨⟨_,hc,by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rcases P.le.eq_or_lt with hh|hh
  · rw [hh,cos_pi_div_two]; exact norm_nonneg _
  obtain ⟨a,ha,he⟩ := P.line hh
  obtain ⟨d,fd,p,x,hp,ho,hx,hs⟩ := mem_convexHull_iff_exists_fintype.mp hz
  apply le_trans _ (Complex.re_le_norm _)
  rw [← hs,Complex.re_sum]
  calc
    _ = ∑ k, p k * cos P.b := by rw [← Finset.sum_mul,ho,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      obtain ⟨j,hj⟩ := hx k
      rw [Complex.smul_re,smul_eq_mul,← hj,he,phase_re,← Real.cos_abs (a j)]
      exact mul_le_mul_of_nonneg_left
        (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) (ha j))
        (hp k)

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.Pair.nearest

