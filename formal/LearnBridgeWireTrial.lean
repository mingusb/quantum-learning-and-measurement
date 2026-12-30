import LearnBridgeWire
import LearnBridgeLabPrice

/-!
# Detector naming and the law of the single surviving bit
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary
namespace Wire
open Calibration ProductTest Info
variable {X Y U I O : Type} [Fintype U] {S : Rule.{0,0} X}
    {Q : Bool → Law Bool} {e d : Equiv.Perm Bool} {B : BinaryDevice} {r N : ℕ}

inductive Signal (S : Rule.{0,0} X) (Q : Bool → Law Bool) (e d : Equiv.Perm Bool) :
    ∀ (U : Type) [Fintype U], (X → Law U) → Prop
  | draw {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (R : Y → X → Law Bool)
      (physical : ∀ y, S (fun x => record (R y x)))
      (L : X → Law Bool)
      (hi : ∀ x a, Integrable (fun y => (run Q e d (R y x)).p a) ν)
      (he : ∀ x a, (L x).p a = ∫ y, (run Q e d (R y x)).p a ∂ν) : Signal S Q e d Bool L


theorem Normal.same (h : Normal Q e d B) (S : Rule.{0,0} X) :
    Signal S Q e d = Lab.BitTrial S B := by
  funext U hU L
  refine propext ⟨fun t => ?_,fun t => ?_⟩
  · cases t with
    | draw ν R hp L hi he =>
      simp_rw [h.run_eq] at hi he
      exact .draw ν R hp L hi he
  cases t with
  | draw ν R hp L hi he =>
    refine .draw ν R hp L ?_ ?_
    · simpa only [h.run_eq] using hi
    simpa only [h.run_eq] using he

theorem Signal.constant {L : X → Law U} (h : Signal S Q e d U L) (hq : Q false = Q true)
    (x y : X) : L x = L y := by
  cases h with
  | draw ν R hp L hi he =>
    apply determined
    rw [he,he]
    exact integral_congr_ae (Eventually.of_forall fun z => congrArg (fun P => P.p true)
      (oblivious hq e d (R z x) (R z y)))

theorem batch_constant {k : ℕ} (D : Batch (Signal S Q e d) k)
    (hq : Q false = Q true) (x y : X) : D.run x = D.run y := by
  have hd (i : Fin k) : D.law i x = D.law i y := (D.allowed i).constant hq x y
  simp only [Batch.run,hd]

#print axioms Normal.same
#print axioms batch_constant

end Wire
end QuantumLearning.Stationary
