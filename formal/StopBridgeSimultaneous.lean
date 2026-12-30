import StopBridgeQuadrature
open Filter MeasureTheory Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Phase.Certification.Integrated.Sampling
variable {Ω V W T : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] 
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {good : Ω → Prop} {f : Ω → V} {m n : ℕ}

variable {b : Fin n → Ω} {w : Fin n → ℝ}

theorem Exact.map (he : Exact μ b w f) (hi : Integrable f μ) (L : V →L[ℝ] W) :
    Exact μ b w (fun x => L (f x)) := by
  let _ := FiniteDimensional.completeSpace ℝ V
  let _ := FiniteDimensional.completeSpace ℝ W
  have hh := congrArg L he
  rw [map_sum,← L.integral_comp_comm hi] at hh
  simpa only [Exact,map_smul] using hh

theorem simultaneous [Fintype T] [IsFiniteMeasure μ] (hg : ∀ᵐ x ∂μ, good x)
    (hf : Integrable f μ) {G : T → Ω → W} (hG : ∀ t, Integrable (G t) μ) :
    ∃ (n : ℕ) (b : Fin n → Ω) (w : Fin n → ℝ), (∀ i, good (b i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = μ.real Set.univ) ∧
      Exact μ b w f ∧ ∀ t, Exact μ b w (G t) := by
  let H : Ω → T → W := fun x t => G t x
  have hi := hf.prodMk (show Integrable H μ from integrable_pi_iff.mpr hG)
  obtain ⟨n,b,w,h₁,h₂,h₃,h⟩ := quadrature hg hi
  refine ⟨n,b,w,h₁,h₂,h₃,h.map hi (ContinuousLinearMap.fst ℝ V (T → W)),fun t => ?_⟩
  exact h.map hi ((ContinuousLinearMap.proj t).comp (ContinuousLinearMap.snd ℝ V (T → W)))

omit [FiniteDimensional ℝ V] in
theorem span_exact {S : Set (Ω → V)} (hs : ∀ g ∈ S, Integrable g μ ∧ Exact μ b w g)
    (hf : f ∈ Submodule.span ℝ S) : Integrable f μ ∧ Exact μ b w f := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hs g hg
  | zero => exact ⟨integrable_zero _ _ _,by simp [Exact]⟩
  | add g h _ _ ih ig =>
    refine ⟨ih.1.add ig.1,?_⟩
    simp only [Exact,Pi.add_apply,smul_add,sum_add_distrib,integral_add ih.1 ig.1,
      show (∑ i, w i • g (b i)) = _ from ih.2,show (∑ i, w i • h (b i)) = _ from ig.2]
  | smul r g _ ih =>
    refine ⟨ih.1.smul r,?_⟩
    unfold Exact
    simp only [Pi.smul_apply,smul_comm (w _) r,← Finset.smul_sum,integral_smul]
    exact congrArg (r • ·) ih.2

#print axioms simultaneous
#print axioms span_exact
end Phase.Certification.Integrated.Sampling
