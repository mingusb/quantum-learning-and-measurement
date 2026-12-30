import WordSpectralDiagonal

/-!
# When the spectral convex hull misses zero all phases fit inside a semicircle
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open Real

theorem orient {n : Type} [Nonempty n] [Fintype n] {e : n → ℂ}
    (h : (0:ℂ) ∉ convexHull ℝ (Set.range e)) :
    ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ i, 0 < (p * e i).re := by
  obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Set.finite_range e).isClosed_convexHull ℝ) h
  rw [map_zero] at hu
  let a := Complex.mk (f 1) (-(f Complex.I))
  have he (z : ℂ) : (a*z).re = f z := by
    have hx : z = z.re • (1:ℂ) + z.im • Complex.I := by
      simp [Complex.real_smul]
    conv_rhs => rw [hx,map_add,map_smul,map_smul]
    simp only [a,Complex.mul_re,smul_eq_mul]
    ring
  have hp (i : n) : 0 < (a*e i).re := by
    rw [he]
    exact hu.trans (hf _ (subset_convexHull ℝ _ (Set.mem_range_self i)))
  have hn : a ≠ 0 := by
    intro ha
    have hh := hp (Classical.arbitrary n)
    simp [ha] at hh
  have hr := norm_pos_iff.mpr hn
  refine ⟨(‖a‖⁻¹:ℝ) • a,?_,fun i => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hr.ne']
  · rw [smul_mul_assoc,Complex.smul_re,smul_eq_mul]
    exact mul_pos (by positivity) (hp i)

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.orient

