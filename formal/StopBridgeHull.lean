import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open Finset

noncomputable section
namespace QuantumLearning.StopBridge


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- At most one more point than the dimension is needed. All selected points have
strictly positive mass, including when the combination lies on a proper face. -/
theorem positive_mixture {x : V} (hx : x ∈ convexHull ℝ K) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → V) (w : ι → ℝ),
      Fintype.card ι ≤ Module.finrank ℝ V + 1 ∧ (∀ i, z i ∈ K) ∧
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • z i = x := by
  obtain ⟨ι, f, z, w, hz, ha, hw, ht, he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  exact ⟨ι, f, z, w, ha.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1), fun i => hz ⟨i, rfl⟩, hw, ht, he⟩

def lottery (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem lottery_compact (ι : Type) [Fintype ι] : IsCompact (lottery ι) := by
  have hx : IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have ht : IsClosed {w : ι → ℝ | ∑ i, w i = 1} := isClosed_eq (by fun_prop) continuous_const
  have hc : IsClosed (lottery ι) := hx.inter ht
  apply (isCompact_pi_infinite (s := fun _ : ι => Set.Icc (0 : ℝ) 1)
    fun _ => isCompact_Icc).of_isClosed_subset hc
  intro w hw i
  exact ⟨hw.1 i, (single_le_sum (f := w) (fun j _ => hw.1 j) (mem_univ i)).trans_eq hw.2⟩

theorem compact_hull (hc : IsCompact K) : IsCompact (convexHull ℝ K) := by
  classical
  let mixtures (n : ℕ) := (fun y : (Fin n → ℝ) × (Fin n → V) => ∑ i, y.1 i • y.2 i) ''
    (lottery (Fin n) ×ˢ {z | ∀ i, z i ∈ K})
  have hmix : ∀ n, IsCompact (mixtures n) := by
    intro n
    exact ((lottery_compact (Fin n)).prod
      (isCompact_pi_infinite (s := fun _ : Fin n => K) fun _ => hc)).image (by fun_prop)
  have he : convexHull ℝ K = ⋃ n ∈ range (Module.finrank ℝ V + 2), mixtures n := by
    ext x
    simp only [Set.mem_iUnion, mem_range]
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hcard, hz, hw, ht, hx'⟩ := positive_mixture hx
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, Nat.lt_succ_of_le hcard, ⟨w ∘ e, z ∘ e⟩, ⟨⟨fun i => (hw (e i)).le,
        (e.sum_comp w).trans ht⟩, fun i => hz (e i)⟩, ?_⟩
      exact (e.sum_comp (fun i => w i • z i)).trans hx'
    · rintro ⟨n, _, ⟨w, z⟩, ⟨⟨hw, ht⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw i) ht
        (fun i _ => subset_convexHull ℝ K (hz i))
  rw [he]
  exact Finset.isCompact_biUnion _ fun n _ => hmix n

theorem dual_dimension (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
    Module.finrank_linearMap, Module.finrank_self, mul_one]

theorem eval_exists (l : (V →L[ℝ] ℝ) →L[ℝ] ℝ) : ∃ v : V, ∀ z, l z = z v := by
  let T : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let L : Module.Dual ℝ (Module.Dual ℝ V) := l.toLinearMap.comp T.toLinearMap
  refine ⟨(Module.evalEquiv ℝ V).symm L, fun z => ?_⟩
  exact (Module.apply_evalEquiv_symm_apply ℝ V z.toLinearMap L).symm

#print axioms positive_mixture
#print axioms compact_hull
#print axioms eval_exists
end QuantumLearning.StopBridge
