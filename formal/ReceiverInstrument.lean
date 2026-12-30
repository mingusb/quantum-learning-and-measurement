import ReceiverProbability
import ReceiverSigned
import ReceiverResiduals

/-!
# All finite readouts on one retained control
-/

noncomputable section
namespace QuantumLearning.Receiver

open _root_.Phase GuardedPhase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

structure Instrument (n m : ℕ) where
  panel : Fin n → Panel
  setting : Fin n → Orientation
  arms : Fin n → Mat Wire
  readout : Fin m → Mat Q
  physical : ∀ i, cross channelSpace (arms i)
  positive : ∀ y, (readout y).PosSemidef
  complete : ∑ y, readout y = 1

variable {n m : ℕ}

def Instrument.rates (B : Instrument n m) (d : Direction) (i : Fin n) :=
  (B.setting i).rate (B.panel i) d

def Instrument.law (B : Instrument n m) (d : Direction) (y : Fin m) :=
  finalLaw fading (B.rates d) B.arms (B.readout y)

def Instrument.nominal (B : Instrument n m) (y : Fin m) :=
  rp (B.readout y) (state (coherence fading B.arms))

theorem Instrument.zero (B : Instrument n m) (d : Direction) (y : Fin m) :
    B.law d y 0 = B.nominal y := finalLaw_zero _ _ _ _

theorem Instrument.probabilities (B : Instrument n m) (d : Direction) (t : ℝ) :
    (∀ y, 0 ≤ B.law d y t) ∧ ∑ y, B.law d y t = 1 := by
  refine ⟨fun y => ?_,state_sum B.complete _⟩
  apply rp_nonneg (B.positive y)
  apply state_psd
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => (B.physical i).disk (phaseAt_valid (fading_valid i) _ _)

theorem Instrument.admissible {fit : Point} {ds : List ℕ} {q : ℝ} (B : Instrument n m)
    (hu : Covers fit (List.ofFn B.panel) ds) (hb : PriceBound ds q) :
    LawControl q (B.law (residual fit)) := by
  have hl := hu.length.symm.trans (List.length_ofFn (f := B.panel))
  obtain ⟨x,rfl⟩ := of_length hl
  obtain ⟨L,hc,hq⟩ := controls_budget (d := B.rates (residual fit)) hb rfl
    (fun i => hu.rate i (B.setting i)) B.physical
  exact controls_law fading_valid B.physical B.positive B.complete hc hq

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Instrument.zero
#print axioms QuantumLearning.Receiver.Instrument.probabilities
#print axioms QuantumLearning.Receiver.Instrument.admissible

