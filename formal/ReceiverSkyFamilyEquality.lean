import ReceiverSkyBands

/-!
# One binary qubit test achieves the optimum for two uncertain families
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver
open Family

variable {ι : Type*} [Fintype ι] {A B : Set (Tape ι)} {N : Submodule ℝ (Tape ι)}

/-- The same test attains both conditional bounds separately. The nuisance
can even take different values under the two hypotheses. -/
theorem uniform_two_families (ha : A.Nonempty) (hb : B.Nonempty)
    (hc : Convex ℝ (gaps A B)) (hs : Small (gaps A B) N) :
    let p := Family.value (gaps A B) N
    ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      (∀ a ∈ A, ∀ x ∈ N, p ≤ (tide_reading hu M).law (a+x) false) ∧
      (∀ b ∈ B, ∀ y ∈ N, p ≤ (tide_reading hu M).law (b+y) true) := by
  intro p
  obtain ⟨L,s,hl,ha',hb'⟩ := phase_bands ha hb hc hs
  obtain ⟨u,hu,he⟩ := decompose_phase L
  let d := least (gaps A B) N
  have hd : 0 ≤ d := Metric.infDist_nonneg
  refine ⟨u,hu,thresholdBasis s d,?_,?_⟩
  · intro a h x hx
    rw [at_phase,← he,map_add,hl _ hx,add_zero]
    exact lower_band hd (ha' a h).1 (ha' a h).2
  · intro b h y hy
    rw [at_phase,← he,map_add,hl _ hy,add_zero]
    exact upper_band hd (hb' b h).1 (hb' b h).2

/-- The minimax value for two convex families with pairwise quotient
distances up to π/2. This is also the optimum over all chord-bounded sensors. -/
theorem family_equality (ha : A.Nonempty) (hb : B.Nonempty)
    (hc : Convex ℝ (gaps A B)) (hs : Small (gaps A B) N) (p : ℝ) :
    ((∃ R, familyGuarantee A B N R p) ↔ p ≤ Family.value (gaps A B) N) ∧
    ((∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
       familyGuarantee A B N (tide_reading hu M) p) ↔ p ≤ Family.value (gaps A B) N) := by
  have opt : p ≤ Family.value (gaps A B) N →
      ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
       familyGuarantee A B N (tide_reading hu M) p := by
    intro hp
    obtain ⟨u,hu,M,h₁,h₂⟩ := uniform_two_families ha hb hc hs
    refine ⟨u,hu,M,?_⟩
    intro a h b h' x hx
    linarith only [hp,h₁ a h x hx,h₂ b h' x hx]
  refine ⟨⟨?_,?_⟩,⟨?_,opt⟩⟩
  · rintro ⟨R,h⟩
    exact family_bound ha hb hs h
  · intro hp
    obtain ⟨u,hu,M,h⟩ := opt hp
    exact ⟨_,h⟩
  · rintro ⟨u,hu,M,h⟩
    exact family_bound ha hb hs h

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.uniform_two_families
#print axioms QuantumLearning.Receiver.Decision.Sky.family_equality
