import LearnBridgeLabSchedule

/-!
# Equivalence to the analytic cascade and a common finite approximation
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
open Mesh
variable {T δ : ℝ} {n m : ℕ}

def inCell (P : Experiment) (hT : 0 < T) (M : Bath E a) (i : Fin P.n) :
    Pulse E (a*step T P.m) :=
  cellPulse M (P.labels i) (show Envelope (P.signal i) from P.legal i)
    (P.placement i) hT (P.whereCell i)

theorem ideal_action (P : Experiment) (hT : 0 < T) (M : Bath E a) (is : List (Fin P.n)) :
    ideal M P.strength (is.map (slot P hT)) =
      value (cascade (is.map (inCell P hT M))) P.strength 1 := by
  induction is with
  | nil =>
    rw [List.map_nil,List.map_nil, ideal, cascade, value_constant]
    rfl
  | cons i is ih =>
    have h := (inCell P hT M i).control
    rw [List.map_cons, List.map_cons, ideal, ih, signed_focus M _ (slot P hT i).legal
      (slot P hT i).ordered P.small, cascade,
      value_convolve (selected_controlled _ h) (cascade_controlled _) P.small]
    rfl

theorem ideal_probability (P : Experiment) (hT : 0 < T) (M : Bath E a) :
    coin P.imag (expect M.e (ideal M P.strength (windows P hT))) = P.run hT M := by
  let ps := (schedule P.whereCell).map (inCell P hT M)
  rw [windows, ideal_action, coin]
  have he := probability_series ps M.unit P.imag P.small
  rw [coeff_tsum ps _ P.small] at he
  change (1 + report P.imag (expect M.e (value (cascade ps) P.strength 1)))/2 =
    probability ps M.e P.imag P.strength
  rw [he]
  ring

theorem finite_experiment (P : Experiment) (hT : 0 < T) (ha : 0 ≤ a) (hδ : 0 < δ) :
    ∃ L : Lab 0 T, Fits a P.strength L (windows P hT) δ :=
  realize ha P.small hδ (covered P hT)

theorem bit_approximation (P : Experiment) (hT : 0 < T) {L : Lab 0 T}
    (h : Fits a P.strength L (windows P hT) δ) (M : Bath E a) :
    |L.bit P.imag M - P.run hT M| ≤ δ/2 := by
  rw [← ideal_probability]
  exact h.bit_close P.small M P.imag

#print axioms ideal_probability
#print axioms finite_experiment
#print axioms bit_approximation

end QuantumLearning.Control.Spin
