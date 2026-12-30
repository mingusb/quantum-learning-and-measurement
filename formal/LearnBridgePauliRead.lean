import LearnBridgePauliSplice

/-!
# A full-duration unitary Pauli experiment for every deterministic pulse program
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op coin coin_bounds)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

structure Laboratory where
  K : Type
  [normK : NormedAddCommGroup K]
  [innerK : InnerProductSpace ℂ K]
  [completeK : CompleteSpace K]
  [finiteK : FiniteDimensional ℂ K]
  drive : Drive K
  read : ℂ → Op (Q K)
  contract : ∀ z, ‖z‖ = 1 → ‖read z‖ ≤ 1

attribute [instance] Laboratory.normK Laboratory.innerK Laboratory.completeK Laboratory.finiteK

namespace Laboratory
variable (R : Laboratory) (imag : Bool)

def last (imag : Bool) : Laboratory where
  K := ℂ
  drive := Drive.bare
  read z := (Real.sqrt (coin imag z) : ℂ) • 1
  contract z hz := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (Real.sqrt_le_one.mpr (coin_bounds imag hz).2)

def insert (b : ℝ) (C : Clock) (isY : Bool) (c : ℂ) (hc : ‖c‖ = 1) : Laboratory where
  K := Q R.K
  drive := R.drive.insert C isY b
  read z := Register.switch isY (R.read (update isY true (z*c))) (R.read (update isY false (z*c)))
  contract _ hz := Register.switch_bound _ (R.contract _ (update_unit _ _ hz hc))
    (R.contract _ (update_unit _ _ hz hc))

def build (imag : Bool) : {l r : ℝ} → Plan l r → Laboratory
  | _, _, .finish _ => last imag
  | _, _, .step (b := b) _ C isY c hc tail => (build imag tail).insert b C isY c hc

def run (M : Bath E a) (l r : ℝ) (z : ℂ) (v : E) :=
  Register.run R.drive.system (R.read z) M l r v

theorem last_run (M : Bath E a) (hl : l ≤ r) {z : ℂ} (hz : ‖z‖ = 1) (v : E) :
    (last imag).run M l r z v = coin imag z * ‖v‖^2 := by
  let S := Drive.bare.system
  let w := Feedback.outgoing M S l r (atom v S.e)
  let c := (Real.sqrt (coin imag z) : ℂ)
  have he : send (c • (1:Op (Q ℂ))) w = c • w := by
    change Readout.sendL (c • (1:Op (Q ℂ))) w = _
    rw [map_smul,smul_apply]
    exact congrArg (c • ·) (Readout.send_one w)
  change ‖send (c • (1:Op (Q ℂ))) w‖^2 = _
  rw [he,norm_smul,show ‖w‖ = ‖v‖ from by
    unfold w
    rw [Feedback.outgoing_norm _ _ hl,atom_norm,S.unit,mul_one]]
  rw [mul_pow,show ‖c‖ = Real.sqrt (coin imag z) from
    (Complex.norm_real _).trans (Real.norm_of_nonneg (Real.sqrt_nonneg _)),
    Real.sq_sqrt (coin_bounds imag hz).1]

#print axioms build
#print axioms last_run

end Laboratory
end Actual
end Spin
end QuantumLearning.Control
