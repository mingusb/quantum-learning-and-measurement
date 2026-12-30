import Mathlib.Analysis.Convex.Intrinsic
import ResetBridgePolar

/-!
# Strict contraction inside a symmetric moment set
-/

noncomputable section
namespace QuantumLearning.Several

open StopBridge Reset.Precision Set

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {x y : E}

/-- The center belongs to the relative interior even for a singular family. -/
theorem center_mem (hc : Convex ℝ K) (hn : K.Nonempty)
    (hs : ∀ z ∈ K, -z ∈ K) : 0 ∈ intrinsicInterior ℝ K := by
  obtain ⟨z,hz⟩ := (intrinsicInterior_nonempty hc).mpr hn
  have h := hs z (intrinsicInterior_subset hz)
  have hh : -z ∈ intrinsicClosure ℝ K := subset_intrinsicClosure h
  apply hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hz hh
  exact ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by simp⟩

theorem contract (hc : Convex ℝ K) (hn : K.Nonempty)
    (hs : ∀ z ∈ K, -z ∈ K) (hx : x ∈ closure K)
    {c : ℝ} (hp : 0 < c) (hq : c < 1) : c • x ∈ K := by
  have hx' : x ∈ intrinsicClosure ℝ K := by rw [intrinsicClosure_eq_closure]; exact hx
  have h₀ := center_mem hc hn hs
  apply intrinsicInterior_subset (𝕜 := ℝ)
  apply hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior h₀ hx'
  exact ⟨1-c,c,sub_pos.mpr hq,hp,by ring,by simp⟩

open scoped Pointwise

omit [FiniteDimensional ℝ E] in
theorem symmetric_hull (hs : ∀ z ∈ K, -z ∈ K) :
    ∀ z ∈ convexHull ℝ K, -z ∈ convexHull ℝ K := by
  have hc := (convex_convexHull ℝ K).neg
  have h : K ⊆ -convexHull ℝ K := fun z hz => subset_convexHull ℝ K (hs z hz)
  exact fun _ hz => convexHull_min h hc hz

#print axioms center_mem
#print axioms contract
#print axioms symmetric_hull
end QuantumLearning.Several
