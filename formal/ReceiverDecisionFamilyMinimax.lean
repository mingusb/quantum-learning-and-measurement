import ReceiverDecisionFamilyReceiver

/-!
# The two exact minimax probabilities for convex waveform uncertainty
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Family

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


variable {ι : Type*} [Fintype ι] {S : Set (Tape ι)} {N : Submodule ℝ (Tape ι)}

def value (S : Set (Tape ι)) (N : Submodule ℝ (Tape ι)) :=
  (1+Real.sin (least S N))/2
def hidden (S : Set (Tape ι)) (N : Submodule ℝ (Tape ι)) :=
  (1+Real.sin (least S N)^2)/2

theorem minimax (hs : S.Nonempty) (hc : Convex ℝ S) (hb : Small S N) (p : ℝ) :
    ((∃ R, apparatus.{0} R ∧ ∀ e ∈ S, ∀ x ∈ N, p ≤ average_success R e x) ↔ p ≤ value S N) ∧
    ((∃ R, apparatus.{0} R ∧ ∀ e ∈ S, ∀ x ∈ N, p ≤ random_sign R e x) ↔ p ≤ hidden S N) ∧
    ((∃ R, apparatus.{0} R ∧ ∀ e ∈ S, ∀ x ∈ N, p ≤ either_sign R e x) ↔ p ≤ hidden S N) := by
  obtain ⟨u,hu,_,ha⟩ := robust hc hb
  have h (R : Sensor (Tape ι) Bool) (hr : ∀ e ∈ S, ∀ x ∈ N, p ≤ either_sign R e x) :
      ∀ e ∈ S, ∀ x ∈ N, p ≤ random_sign R e x :=
    fun e he x hx => (hr e he x hx).trans (either_le _ _ _)
  have g (hp : p ≤ hidden S N) : ∀ e ∈ S, ∀ x ∈ N, p ≤ either_sign (tide_reading hu dark) e x :=
    fun e he x hx => hp.trans (ha e he x hx).2
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨R,_,hh⟩
    exact calibrated_upper hs hb R hh
  · intro hp
    exact ⟨_,prescribed hu (tilted _),fun e he x hx => hp.trans (ha e he x hx).1⟩
  · rintro ⟨R,hr,hh⟩
    exact uncalibrated_upper hs hb hr hh
  · intro hp
    exact ⟨_,prescribed hu dark,h _ (g hp)⟩
  · rintro ⟨R,hr,hh⟩
    exact uncalibrated_upper hs hb hr (h R hh)
  · intro hp
    exact ⟨_,prescribed hu dark,g hp⟩

end QuantumLearning.Receiver.Decision.Family

#print axioms QuantumLearning.Receiver.Decision.Family.minimax

