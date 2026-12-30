import LearnBridgeSingleReference

/-!
# Local projection and reinitialization of the exposed spin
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

def root : ℂ := ↑(Real.sqrt 2)

theorem root_sq : ‖root‖^2 = 2 := by
  rw [root,Complex.norm_real,Real.norm_of_nonneg (by positivity),Real.sq_sqrt (by norm_num)]

def branch := root • reset isY nextY pos

theorem mass (x : Space) : ‖branch isY nextY pos x‖^2 = 2 * ‖select isY pos x‖^2 := by
  rw [branch,op_smul,norm_smul,mul_pow,root_sq,prep]

theorem complete :
    effect (branch isY nextY true) + effect (branch isY nextY false) = (2:ℝ) • (1:Op Space) := by
  let A := branch isY nextY true
  let B := branch isY nextY false
  refine ContinuousLinearMap.coe_injective ?_
  refine (ext_inner_map _ _).mp (fun x => ?_)
  change inner ℂ ((effect A + effect B) x) x = inner ℂ ((2:ℝ) • x) x
  rw [op_add,inner_add_left,effect,effect,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,two_smul,inner_add_left]
  simp only [inner_self_eq_norm_sq_to_K]
  have h : ‖A x‖^2 + ‖B x‖^2 = ‖x‖^2 + ‖x‖^2 := by
    unfold A B
    rw [mass,mass,← mul_add,Register.select_norm,two_mul]
  exact_mod_cast h

def instrument : Instrument (reference fair) Space Space where
  stack := branch isY nextY
  integrable := Integrable.of_finite
  total := by rw [fair_integral,complete,smul_smul]; norm_num

theorem update_vector (v : Q E) :
    send ((instrument isY nextY).stack pos) (place (1:ℂ) v) =
      atom (root • outcome isY pos v) (state nextY) := by
  change Readout.sendL (root • reset isY nextY pos) (place (1:ℂ) v) = _
  rw [map_smul,smul_apply]
  change root • send (reset isY nextY pos) _ = _
  rw [reset_vector,Joint.smul_atom]

#print axioms complete
#print axioms instrument
#print axioms update_vector

end Single
end Actual
end Spin
end QuantumLearning.Control
