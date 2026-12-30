import ReceiverSkyTwoFamilies

/-!
# A phase threshold between two uncertain families of incident signals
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

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B : Set E} {N : Submodule ℝ E}

/-- The threshold is the supremum of the lower family's phases. No nearest
pair, compactness or boundedness in the rejected directions is required. -/
theorem phase_bands (ha : A.Nonempty) (hb : B.Nonempty)
    (hc : Convex ℝ (gaps A B)) (hs : Small (gaps A B) N) :
    let d := least (gaps A B) N
    ∃ (L : Phase E) (s : ℝ), Rejects L N ∧
      (∀ a ∈ A, d ≤ d+s-L.eval a ∧ d+s-L.eval a ≤ π/2) ∧
      (∀ b ∈ B, d ≤ L.eval b-s ∧ L.eval b-s ≤ π/2) := by
  intro d
  obtain ⟨L,hl,ht⟩ := phase_family N hc
  have pair (a : E) (ha : a ∈ A) (b : E) (hb : b ∈ B) :
      d ≤ L.eval b-L.eval a ∧ L.eval b-L.eval a ≤ π/2 := by
    rw [← map_sub]
    exact phase_interval hl hs ht (show b-a ∈ gaps A B from ⟨a,ha,b,hb,rfl⟩)
  let s := sSup (L.eval '' A)
  have bound (b : E) (hn : b ∈ B) : s ≤ L.eval b - d := by
    apply csSup_le (ha.image _)
    rintro _ ⟨a,ha,rfl⟩
    linarith only [(pair a ha b hn).1]
  obtain ⟨b₀,hb₀⟩ := hb
  have sup (a : E) (ha : a ∈ A) : L.eval a ≤ s := by
    have hi : BddAbove (L.eval '' A) := by
      refine ⟨L.eval b₀ - d,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      linarith only [(pair x hx b₀ hb₀).1]
    exact le_csSup hi (mem_image_of_mem _ ha)
  refine ⟨L,s,hl,?_,?_⟩
  · intro a h
    constructor <;> linarith only [sup a h,(pair a h b₀ hb₀).2,bound b₀ hb₀]
  · intro b h
    obtain ⟨a₀,ha₀⟩ := ha
    constructor <;> linarith only [bound b h,sup a₀ ha₀,(pair a₀ ha₀ b h).2]
end

/-- A single rotation works across both bands. -/
def thresholdBasis (s d : ℝ) := Family.rotate (π/4-d/2-s)

theorem lower_band {s d t : ℝ} (hd : 0 ≤ d)
    (hl : d ≤ d+s-t) (hu : d+s-t ≤ π/2) :
    (1+Real.sin d)/2 ≤ prob (thresholdBasis s d) t false := by
  have h := Family.hit hd hl hu
  rw [Family.tilted,Family.positive_probability,
    show π/4-d/2+(d+s-t) = π/2-(π/4-d/2-s+t) by ring,Real.sin_pi_div_two_sub,
    Real.cos_add] at h
  simp [thresholdBasis,prob,Family.rotate,intensity]
  linarith only [h]

theorem upper_band {s d t : ℝ} (hd : 0 ≤ d)
    (hl : d ≤ t-s) (hu : t-s ≤ π/2) :
    (1+Real.sin d)/2 ≤ prob (thresholdBasis s d) t true := by
  have h := Family.hit hd hl hu
  rw [Family.tilted,Family.positive_probability] at h
  rw [thresholdBasis,Family.positive_probability,
    show π/4-d/2-s+t = π/4-d/2+(t-s) by ring]
  exact h

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.phase_bands
#print axioms QuantumLearning.Receiver.Decision.Sky.lower_band
#print axioms QuantumLearning.Receiver.Decision.Sky.upper_band
