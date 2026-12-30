import LearnBridgeQubitY

/-!
# Two classical coins and the recorded qubit outcome
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}
variable {u v : ℕ → Op E} {D D' : Op E}

/-- A plus or minus pulse. The second coordinate is absent after a Z preparation,
and otherwise records the result of measuring Y. -/
abbrev Out := Bool × Option Bool

def sign (s : Bool) : ℂ := if s then 1 else -1

def record (s : Bool) (o : Out) := sign o.1 * o.2.elim (weightZ s) sign

theorem record_norm (s : Bool) (o : Out) : ‖record s o‖ = 1 := by
  rcases o with ⟨b,_|y⟩
  · cases b <;> simp [sign, record, weightZ_norm]
  cases b <;> cases y <;> simp [sign,record]

def branch (U V : Op E) : Option Bool → Op E
  | none => U
  | some y => yBranch y U V

def result (u : ℕ → Op E) (x : ℝ) (o : Out) :=
  if o.1 then branch (value u x) (value u (-x)) o.2
  else branch (value u (-x)) (value u x) o.2

def component (s : Bool) (U V X : Op E) :=
  (2:ℂ)⁻¹ • (weightZ s • effect U X +
    (effect (yBranch true U V) X - effect (yBranch false U V) X))

theorem value_instrument (s : Bool) (hu : Controlled u R) (hx : |x| ≤ 1) (X : Op E) :
    value (instrument s u) x X = component s (value u x) (value u (-x)) X := by
  rw [instrument, value_mean ((sandwich_controlled hu hu).phase (weightZ_norm s).le)
    (quadrature_controlled hu) hx, value_phase _ (sandwich_controlled hu hu) hx,
    act_smul, act_add, act_smul,
    value_sandwich hu hu hx, value_quadrature hu hx]
  rfl

theorem value_selected (s : Bool) (hu : Controlled u R) (hx : |x| ≤ 1) (X : Op E) :
    value (selected s u) x X =
    (4:ℂ)⁻¹ • ∑ o : Out, record s o • effect (result u x o) X := by
  have hv := reflected_controlled hu
  rw [selected, value_mean (instrument_controlled s hu)
    ((instrument_controlled s hv).phase (by simp)) hx, value_phase _ (instrument_controlled s hv) hx,
    act_smul, act_add, act_smul,
    value_instrument s hu hx, value_instrument s hv hx, value_reflected, value_reflected, neg_neg]
  simp [component, Fintype.sum_prod_type, Fintype.sum_option, result, record, sign,
    branch]
  module

#print axioms record_norm
#print axioms value_selected

end QuantumLearning.Control.Probe
