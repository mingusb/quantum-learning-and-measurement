import LearnBridgeWeakPairings

/-!
# Separate variables retain weak convergence against arbitrary integrable tests
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration.Subsequence
open scoped Classical
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {u : ℕ → Ω → ℂ} {v : ℕ → Y → ℂ} {f : Ω × Y → ℂ} {B C : ℝ}

theorem paired_swap (u : Ω → ℂ) (v : Y → ℂ) (f : Ω × Y → ℂ) :
    paired ν μ v u (f ∘ Prod.swap) = paired μ ν u v f := by
  unfold paired
  rw [← integral_prod_swap (μ := μ) (ν := ν)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Function.comp_apply,Prod.fst_swap,Prod.snd_swap,mul_comm]

theorem Stable.tensor (h : Stable μ u) (k : Stable ν v)
    (hu : ∀ n, Measurable (u n)) (hb : ∀ n x, ‖u n x‖ ≤ B) (hb' : 0 ≤ B)
    (hv : ∀ n, Measurable (v n)) (hc : ∀ n y, ‖v n y‖ ≤ C) (hc' : 0 ≤ C) :
    Stable (μ.prod ν) (fun n p => u n p.1 * v n p.2) := by
  intro f hf
  by_contra hh
  rw [Metric.cauchySeq_iff] at hh
  push Not at hh
  obtain ⟨ε,he,hN⟩ := hh
  choose i hi j hj hn using hN
  have hi' : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  have hj' : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have h₁ := h.paired_difference (v := fun n => v (i n)) hu hb
    (fun n => hv _) (fun n => hc _) hc' hf hi' hj'
  have h₂ := k.paired_difference (v := fun n => u (j n)) hv hc
    (fun n => hu _) (fun n => hb _) hb'
    (Measure.measurePreserving_swap.integrable_comp_of_integrable hf) hi' hj'
  simp_rw [paired_swap] at h₂
  have h₃ := h₁.add h₂
  simp only [sub_add_sub_cancel,zero_add] at h₃
  obtain ⟨n,hx⟩ := (Metric.tendsto_nhds.mp h₃ ε he).exists
  rw [dist_zero_right,← dist_eq_norm] at hx
  exact (hn n).not_gt hx

omit [SFinite μ] [SFinite ν] in
theorem Stable.transport (e : Ω ≃ᵐ Y) (he : MeasurePreserving e μ ν)
    (h : Stable μ (fun n => v n ∘ e)) : Stable ν v := by
  intro f hf
  have hh := h _ (he.integrable_comp_of_integrable hf)
  have eq (n) : (∫ x, (v n ∘ e) x * (f ∘ e) x ∂μ) = ∫ y, v n y * f y ∂ν :=
    he.integral_comp' (fun y => v n y * f y)
  simpa only [eq] using hh

#print axioms Stable.tensor
#print axioms Stable.transport

end QuantumLearning.Calibration.Subsequence
