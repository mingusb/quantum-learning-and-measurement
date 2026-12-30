import LearnBridgeSeqMoments
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Every fixed coherent response is Cauchy on this same subsequence
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Subsequence
open Calibration.Subsequence Mesh
open scoped Classical
universe u
variable {T a : ℝ} {p q : ℕ} {X : Type*} {M : X → Device.{u} a} {z : ℕ → X}

theorem add {I : Type*} (s : Finset I) (f : ℕ → I → ℂ)
    (hf : ∀ i, CauchySeq (fun n => f n i)) :
    CauchySeq (fun n => ∑ i ∈ s, f n i) := by
  choose g hg using fun i => cauchySeq_tendsto_of_complete (hf i)
  exact (tendsto_finsetSum (f := fun i n => f n i) s (fun i _ => hg i)).cauchySeq

theorem total (f : ℕ → ℕ → ℂ) (hf : ∀ i, CauchySeq (fun n => f n i))
    (g : ℕ → ℝ) (hg : Summable g) (h : ∀ n i, ‖f n i‖ ≤ g i) :
    CauchySeq (fun n => ∑' i, f n i) := by
  choose a ha using fun i => cauchySeq_tendsto_of_complete (hf i)
  exact (tendsto_tsum_of_dominated_convergence (f := f) hg ha (Eventually.of_forall h)).cauchySeq

theorem Moments.layer (hm : Moments T M z) (W : Weight) (k : ℕ) :
    CauchySeq (fun n => W.layer T (M (z n)).bath k) := by
  refine add _ _ fun q => add _ _ fun K => add _ _ fun J => ?_
  refine hm q (k-q) K J (W.eval K J) ?_
  have hi : IntegrableOn (fun _ => (1:ℝ)) (simplex T q ×ˢ simplex T (k-q)) volume :=
    integrableOn_const (double_finite _ _ _)
  exact hi.mono' (W.measurable K J).aestronglyMeasurable
    (Eventually.of_forall (W.bounded K J))

theorem Moments.response (hm : Moments T M z) (ha : 0 < a) (ht : 0 ≤ T) (W : Weight) :
    CauchySeq (fun n => W.response T (M (z n)).bath) :=
  total _ (hm.layer W) _ (majorant_sum 1 (6*a*T)).summable (fun _ => W.layer_bound ha ht _)

theorem Moments.trial (hm : Moments T M z) (ha : 0 < a) (ht : 0 ≤ T) (S : Trial) :
    CauchySeq (fun n => S.read T (M (z n)).bath) := by
  have h := hm.response ha ht S.setting.weight
  simp_rw [← S.setting.born_response ha ht] at h
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete h
  exact (Complex.continuous_re.continuousAt.tendsto.comp hc).cauchySeq

#print axioms Moments.layer
#print axioms Moments.trial

end Subsequence
end QuantumLearning.Control
