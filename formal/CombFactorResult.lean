import CombFactorProtocol

/-!
# Minimum over all protocols using legal reference inputs

A single finite trial witnesses every strict suboptimality of a proposed
upper bound. Thus even choosing a subsequence of favorable worst charges
cannot improve the minimum.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open scoped Matrix.Norms.Elementwise
variable {J : Response P}

theorem protocol_eventually (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    {a : ℝ} (h : a ∉ upperBounds (allDualValues κ J))
    {d : ℕ → Protocol P}
    (hu : TendstoUniformlyOn (fun n => ((d n).response κ).top) J.top atTop boundary) :
    ∃ (G : Register) (t : Tester P G), ∀ᶠ n in atTop, a < t.spend (d n).process := by
  have hx : ∃ x ∈ allDualValues κ J, a < x := by
    by_contra! h'
    exact h (fun _ h₀ => h' _ h₀)
  obtain ⟨_,⟨_,⟨G,t,rfl⟩,Z,hz,rfl⟩,hx'⟩ := hx
  refine ⟨G,t,?_⟩
  filter_upwards [(protocol_score_limit hk hj t hz hu).eventually_const_lt hx'] with n hn
  exact hn.trans_le ((d n).lower hk t ⟨Z,hz,rfl⟩)

theorem protocol_minimum (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef)
    (hb : BddAbove (allDualValues κ J)) :
    ∃ (d : ℕ → Apparatus P) (a : ℝ), PhysicalRealization κ J d a ∧
      IsLUB (allDualValues κ J) a ∧ IsLUB (individualCosts κ J) a ∧
      IsLeast (protocolCosts κ J) a ∧
      ∀ {G} (t : Tester P G), IsLUB (dualValues κ t.F J.top) (dualCost κ t.F J.top) ∧
        IsLeast (protocolCharges κ J t) (dualCost κ t.F J.top) := by
  obtain ⟨d,a,hd,hl,hl',_⟩ := physical_synthesis hk ha ho h hj hs hb
  refine ⟨d,a,hd,hl,hl',⟨physical_subset_protocol (hd.member ha), fun _ h' => hl.2 (protocol_lower hk hj h')⟩,
    fun t => ?_⟩
  obtain ⟨hu,hm⟩ := hd.tester_minimum hk hj t
  refine ⟨hu, physicalCharges_subset hm.1, ?_⟩
  rintro _ ⟨v,hv,he⟩
  exact hu.2 (protocol_tester_lower hk hj t hv he (fun _ => le_rfl))

theorem protocol_minimum_finite (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef) :
    BddAbove (allDualValues κ J) ↔ (protocolCosts κ J).Nonempty := by
  constructor
  · intro hb
    obtain ⟨_,a,_,_,_,hl,_⟩ := protocol_minimum hk ha ho h hj hs hb
    exact ⟨a,hl.1⟩
  · rintro ⟨a,ha'⟩
    exact ⟨a,protocol_lower hk hj ha'⟩

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.protocol_eventually
#print axioms QuantumLearning.CombFactor.protocol_minimum
#print axioms QuantumLearning.CombFactor.protocol_minimum_finite
