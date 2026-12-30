import WordSpectralReadout

/-!
# One parallel strategy for all quantum responses and all selections
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory
open Real

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {o : Ω → Type} [DecidableEq ι] [Fintype Ω] [∀ w, Fintype (o w)]

variable {U V : Gates n} (P : ∀ i, Pair (U i) (V i))

theorem Normalized.unit {A : Blocks n slots o} (h : Normalized A) (hu : Valid U) :
    ‖response A U‖ = 1 := by
  nlinarith [h U hu,norm_nonneg (response A U)]

instance probeDecision [Fintype ι] (B : Probe n) : DecidableEq B.register := Classical.typeDecidableEq _

variable [∀ i, Nonempty (n i)] [Nonempty Ω]

theorem spectral_comparison (hu : Valid U) (hv : Valid V) (slots : Ω → Finset ι) :
    ∃ (w : Ω) (B : Probe (fun i : slots w => n i)),
      Covered slots (fun i => (P i).b) (∑ i ∈ slots w, (P i).b) ∧
      ‖⟪B.state (select (slots w) U),B.state (select (slots w) V)⟫_ℂ‖ =
        cos (min (π/2) (∑ i ∈ slots w, (P i).b)) ∧
      ∀ {o : Ω → Type} [∀ w, Fintype (o w)] (A : Blocks n slots o), Normalized A →
        Reproduces (B.state (select (slots w) U)) (B.state (select (slots w) V))
          (response A U) (response A V) := by
  obtain ⟨w,B,hw,hB⟩ := best P slots
  refine ⟨w,B,hw,hB,?_⟩
  intro o ho A h
  exact readout (simulate (B.state_unit (select_valid _ hu)) (B.state_unit (select_valid _ hv))
    (h.unit hu) (h.unit (center_valid P hv)) (hB.trans_le (h.overlap P hu hw)))
      (center_reduced P A)

theorem universal (hu : Valid U) (hv : Valid V) (slots : Ω → Finset ι) :
    ∃ (w : Ω) (B : Probe (fun i : slots w => n i)),
      ∀ {o : Ω → Type} [∀ w, Fintype (o w)] (A : Blocks n slots o), Normalized A →
        Reproduces (B.state (select (slots w) U)) (B.state (select (slots w) V))
          (response A U) (response A V) := by
  let p i := Classical.choice (choosePair (hu i) (hv i))
  obtain ⟨w,B,_,_,h⟩ := spectral_comparison p hu hv slots
  exact ⟨w,B,h⟩

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.Normalized.unit
#print axioms QuantumLearning.WordSpectral.spectral_comparison
#print axioms QuantumLearning.WordSpectral.universal

