import LearnBridgeSingleRandom

/-!
# Every calibration bit is returned by the actual two-dimensional laboratory
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

open Feedback (Instrument outgoing)
open Cq (Post)
open Readout (Detector)
open ProbabilityTheory
universe u
variable {Z : Type*} {M : Z → Device.{u} a} {d n : ℕ}
    {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I : Type} [Fintype I] [DecidableEq I]
    {P : Z → Cq.State Ω I} {μ : Z → Measure Ω}
    [FiniteDimensional ℂ H] {v : ∀ x, Joint (M x).E (Q H)}
variable (x y z : Z)

namespace Single
open Register (place select)
open Volterra (evolve evolve_intertwine)
open Joint (interaction interaction_generator)
open Setting (send_atom)
open Probe (coin coin_bounds)
open Readout (effect reduced)
variable (isY nextY pos imag : Bool) (C : Clock)

theorem sweep (hT : 0 ≤ T) (M : Z → Device.{u} a) (P : Sweep (Plan 0 T)) :
    Possible T M (fun x => sweepMass (M x).bath P imag 1 (M x).bath.e) := by
  induction P with
  | fixed L =>
    obtain ⟨μ,h,he⟩ := start imag M L
    exact ⟨_,basis L,μ,h,he⟩
  | fair P R hP hR =>
    let p (b : Bool) x := sweepMass (M x).bath (if b then P else R) imag 1 (M x).bath.e
    have hp : ∀ b, Possible T M (p b) := fun b => by cases b; exact hR; exact hP
    have he (x : Z) : sweepMass (M x).bath (Sweep.fair P R) imag 1 (M x).bath.e =
        fair.average (fun b => p b x) := by
      simp only [sweepMass,Sweep.avg,Lottery.average,Fintype.sum_bool,p,fair,smul_eq_mul,
        Bool.false_eq_true,↓reduceIte]
      ring
    simp_rw [he]
    exact random hT fair hp
  | draw w K h =>
    let : MeasurableSpace Choice := ⊤
    have : MeasurableSingletonClass Choice := ⟨fun _ => trivial⟩
    exact random hT w h

theorem bit (hT : 0 ≤ T) (M : Z → Device.{u} a) (B : Bit T) :
    Possible T M (fun x => B.read (M x).bath) := by
  simp_rw [Bit.plans_mass]
  exact sweep _ hT _ _

theorem bernoulli (hT : 0 ≤ T) (M : Z → Device.{u} a) (B : Bit T) :
    Observed T M (fun x => Calibration.record (Calibration.coin (binary T M B x))) := by
  obtain ⟨μ,h,he⟩ := (bit hT M B).actual
  have hh (x : Z) : Calibration.record (Calibration.coin (binary T M B x)) = μ x := by
    have := h.enlarge.probability x
    have ht : (μ x).real {false} = 1 - B.read (M x).bath := by
      rw [show ({false} : Set Bool) = {true}ᶜ from by ext y; cases y <;> simp,
        measureReal_compl (measurableSet_singleton true),probReal_univ,he]
    refine Measure.ext_of_singleton fun b => ?_
    rw [Calibration.record_apply _ (measurableSet_singleton b),
      ← ENNReal.ofReal_toReal (measure_ne_top (μ x) {b})]
    change _ = ENNReal.ofReal ((μ x).real {b})
    cases b <;> simp [ProductTest.Law.avg,Calibration.coin,ht,he,binary]
  rw [funext hh]
  exact h

#print axioms bit
#print axioms bernoulli

end Single
end Actual
end Spin
end QuantumLearning.Control
