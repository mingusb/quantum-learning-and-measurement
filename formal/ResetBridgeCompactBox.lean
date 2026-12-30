import ResetBridgeScaleLate

/-!
# Uniformity over a varying feasible set
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


open Filter Topology
namespace Candidate

variable {α : Type*} {F : Filter α} {f : α → Candidate}


theorem compact_box {g : α → ℝ} {x : ℝ} (f : α → Candidate)
    (h : ∀ L : Filter α, L ≤ F → L.NeBot →
      ∀ p t, p ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
        Tendsto (fun i => (f i).p) L (𝓝 p) → Tendsto (fun i => (f i).t) L (𝓝 t) →
          Tendsto g L (𝓝 x)) : Tendsto g F (𝓝 x) := by
  by_contra hn
  obtain ⟨s,hs,hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  let L := F ⊓ 𝓟 {i | g i ∉ s}
  have hL : L.NeBot := by
    refine inf_principal_neBot_iff.mpr ?_
    intro U hU
    obtain ⟨i,h₁,h₂⟩ := (hf.and_eventually hU).exists
    exact ⟨i,h₂,h₁⟩
  let u : α → ℝ × ℝ := fun i => ((f i).p,(f i).t)
  have he : Tendsto u L (𝓟 (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)) :=
    tendsto_principal.mpr (Eventually.of_forall fun i => ⟨(f i).valid.prior,(f i).valid.factor⟩)
  obtain ⟨⟨p,t⟩,⟨hp,ht⟩,hc⟩ := (isCompact_Icc.prod isCompact_Icc).exists_mapClusterPt he
  obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp hc
  have hv := h U (hU.trans inf_le_left) inferInstance p t hp ht hu.fst_nhds hu.snd_nhds
  have hh : ∀ᶠ i in (U : Filter α), g i ∉ s :=
    le_principal_iff.mp (show (U : Filter α) ≤ 𝓟 {i | g i ∉ s} from hU.trans inf_le_right)
  obtain ⟨_,h₁,h₂⟩ := (hh.and (hv.eventually hs)).exists
  exact h₁ h₂

lemma continuous_limiting : Continuous (fun y : ℝ × ℝ => limiting y.1 y.2) := by
  unfold limiting earlyPart latePart
  fun_prop

lemma pointwise_limit (hp : Tendsto (fun i => (f i).p) F (𝓝 p))
    (ht : Tendsto (fun i => (f i).t) F (𝓝 t)) :
    Tendsto (fun i => limiting (f i).p (f i).t) F (𝓝 (limiting p t)) := by
  simpa only [Function.comp_def] using
    (continuous_limiting.continuousAt (x := (p,t))).tendsto.comp (hp.prodMk_nhds ht)

theorem uniform (h : shrinks F f) :
    Tendsto (fun i => (f i).value - limiting (f i).p (f i).t) F (𝓝 0) := by
  refine compact_box (F := F) (g := fun i => (f i).value - limiting (f i).p (f i).t)
    (x := 0) f ?_
  intro L hl _ p t h₀ h₁ hp ht
  have h' : Tendsto (fun i => (f i).γ.θ) F (𝓝 0) := h
  have hs := joint_limit (f := f) (F := L) (h'.mono_left hl) hp ht h₀.1 h₁.2
  have ht' := pointwise_limit (f := f) hp ht
  have he := hs.sub ht'
  rw [sub_self] at he
  exact he

theorem uniform_over_domain :
    Tendsto (fun c : Candidate => c.value-limiting c.p c.t)
      (comap (fun c : Candidate => c.γ.θ) (𝓝 0)) (𝓝 0) :=
  uniform (f := id) tendsto_comap

end Candidate
end Three
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Three.Candidate.compact_box
#print axioms QuantumLearning.GatePair.Three.Candidate.uniform_over_domain
