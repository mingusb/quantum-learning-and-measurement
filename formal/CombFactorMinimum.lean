import CombFactorFees

/-!
# Simultaneous physical minimum for a continuous causal Choi response

Every bounded dual optimum is the least limiting worst-tester charge.
A single sequence of explicit finite pulse apparatuses also approaches
the minimum for each tester separately. The lower bound allows arbitrary
physical devices, memory dimensions and finite serial compositions.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open scoped Matrix.Norms.Elementwise
variable {J : Response P} {a : ℝ}

/-- Limiting charges with one tester fixed before optimization. -/
def physicalCharges (κ : ℝ) (J : Response P) (t : Tester P G) : Set ℝ :=
  {a | ∃ d : ℕ → Device P,
    TendstoUniformlyOn (fun n => ((d n).response κ).top) J.top atTop boundary ∧
    Tendsto (fun n => t.spend (d n).process) atTop (𝓝 a)}

theorem PhysicalRealization.tester_minimum {w : ℕ → Apparatus P}
    (h : PhysicalRealization κ J w a) (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (t : Tester P G) :
    IsLUB (dualValues κ t.F J.top) (dualCost κ t.F J.top) ∧
    IsLeast (physicalCharges κ J t) (dualCost κ t.F J.top) := by
  have lower : ∀ b ∈ physicalCharges κ J t, b ∈ upperBounds (dualValues κ t.F J.top) := by
    rintro _ ⟨d,hu,he⟩
    exact device_tester_lower hk hj t hu he (fun _ => le_rfl)
  have mem : dualCost κ t.F J.top ∈ physicalCharges κ J t := by
    refine ⟨fun n => (w n).device κ, ?_, ?_⟩
    · simp only [Apparatus.response_eq]
      exact h.uniform
    · rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h.charges ε hε] with n hn
      change dist (t.spend ((w n).process κ)) _ < ε
      rw [Tester.spend_eq, Real.dist_eq]
      exact hn t
  have hl := dualCost_lub hk ⟨_, lower _ mem⟩
  exact ⟨hl, mem, fun _ hb => hl.2 (lower _ hb)⟩

theorem bandquantum (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef)
    (hb : BddAbove (allDualValues κ J)) :
    ∃ (d : ℕ → Apparatus P) (a : ℝ), PhysicalRealization κ J d a ∧
      IsLUB (allDualValues κ J) a ∧ IsLUB (individualCosts κ J) a ∧
      IsLeast (physicalCosts κ J) a ∧
      ∀ {G} (t : Tester P G), IsLUB (dualValues κ t.F J.top) (dualCost κ t.F J.top) ∧
        IsLeast (physicalCharges κ J t) (dualCost κ t.F J.top) := by
  obtain ⟨d,a,hd,hl,hl',_⟩ := physical_synthesis hk ha ho h hj hs hb
  exact ⟨d,a,hd,hl,hl',⟨hd.member ha, fun _ h' => hl.2 (device_lower hk hj h')⟩,
    fun t => hd.tester_minimum hk hj t⟩

theorem bandquantum_finite (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef) :
    BddAbove (allDualValues κ J) ↔ (physicalCosts κ J).Nonempty := by
  constructor
  · intro hb
    obtain ⟨_,a,_,_,_,hl,_⟩ := bandquantum hk ha ho h hj hs hb
    exact ⟨a,hl.1⟩
  · rintro ⟨a,ha'⟩
    exact ⟨a,device_lower hk hj ha'⟩

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.PhysicalRealization.tester_minimum
#print axioms QuantumLearning.CombFactor.bandquantum
#print axioms QuantumLearning.CombFactor.bandquantum_finite
