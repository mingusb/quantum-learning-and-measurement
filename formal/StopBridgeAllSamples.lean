import StopBridgeSimultaneous
open Filter MeasureTheory Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Phase.Certification.Integrated.Sampling
variable {Ω V W T : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] 
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {good : Ω → Prop} {f : Ω → V} {m n : ℕ}

def Small {A B : Type} [AddCommGroup B] [Module ℝ B] (G : A → B) :=
  (Submodule.span ℝ (Set.range G)).FG

theorem sample [IsFiniteMeasure μ] (hg : ∀ᵐ x ∂μ, good x)
    (hf : Integrable f μ) {G : T → Ω → W} (hG : ∀ t, Integrable (G t) μ) (h : Small G) :
    ∃ (n : ℕ) (b : Fin n → Ω) (w : Fin n → ℝ), (∀ i, good (b i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = μ.real Set.univ) ∧
      Exact μ b w f ∧ ∀ t, Exact μ b w (G t) := by
  classical
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h
  have hi : ∀ g ∈ s, Integrable g μ := by
    intro g hg
    obtain ⟨t,rfl⟩ := hs hg
    exact hG t
  obtain ⟨n,b,w,hb,hw,h₁,h₂,h₃⟩ := simultaneous hg hf
    (G := fun g : ↥s => g.val) (fun g => hi g g.property)
  refine ⟨n,b,w,hb,hw,h₁,h₂,fun t => (span_exact (S := ↑s)
    (fun g hg => ⟨hi g hg,h₃ ⟨g,hg⟩⟩) ?_).2⟩
  rw [← he]
  exact Submodule.subset_span ⟨t,rfl⟩

omit [FiniteDimensional ℝ V] in
theorem Exact.positive {b : Fin n → Ω} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (he : Exact μ b w f) : (∑ i : {i // 0 < w i}, w i • f (b i)) = ∫ x, f x ∂μ := by
  rw [← show (∑ i, w i • f (b i)) = _ from he]
  let s := univ.filter (fun i => 0 < w i)
  rw [← Finset.sum_subtype s (fun i => by simp [s]) (fun i => w i • f (b i))]
  apply Finset.sum_filter_of_ne
  intro i _ hi
  exact (hw i).lt_of_ne' (fun h => hi (by simp [h]))

theorem positive_sample [IsFiniteMeasure μ] (hg : ∀ᵐ x ∂μ, good x)
    (hf : Integrable f μ) {G : T → Ω → W} (hG : ∀ t, Integrable (G t) μ) (h : Small G) :
    ∃ (I : Type) (_ : Fintype I) (b : I → Ω) (w : I → ℝ), (∀ i, good (b i)) ∧
      (∀ i, 0 < w i) ∧ (∑ i, w i • f (b i) = ∫ x, f x ∂μ) ∧
      ∀ t, (∑ i, w i • G t (b i)) = ∫ x, G t x ∂μ := by
  obtain ⟨n,b,w,hb,hw,_,he,ht⟩ := sample hg hf hG h
  exact ⟨{i // 0 < w i},inferInstance,fun i => b i,fun i => w i,fun i => hb i,
    fun i => i.property,he.positive hw,fun t => (ht t).positive hw⟩

#print axioms positive_sample
end Phase.Certification.Integrated.Sampling
