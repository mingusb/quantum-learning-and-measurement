import LearnBridgePathChoices

/-!
# Drawing all classical coins before the coherent experiment
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
namespace Spin
open Probe Volterra Joint

variable {l b r t : ℝ} {j : Fin 3} {g : Choice}

variable [CompleteSpace E] (M : Bath E a)

def chooseStep (p : Path l b) (isY : Bool) (c : ℂ) (hc : ‖c‖ = 1)
    (P : Sweep (Plan b r)) : Sweep (Plan l r) :=
  p.sweep.bind fun w => P.bind fun tail => .fixed (.step p.ordered w isY c hc tail)

def chooseJoint (p : Path l b) (s : Bool) (c : ℂ) (hc : ‖c‖ = 1)
    (P : Sweep (Plan b r)) : Sweep (Plan l r) :=
  .fair (chooseStep p false (c*weightZ s) (by rw [norm_mul,hc,weightZ_norm,one_mul]) P)
    (chooseStep p true c hc P)

def Lab.plans : {l r : ℝ} → Lab l r → Sweep (Plan l r)
  | _, _, .finish hl => .fixed (.finish hl)
  | _, _, .skip p tail => chooseStep p false 1 norm_one tail.plans
  | _, _, .mark s p q tail =>
      .fair (chooseJoint p s 1 norm_one tail.plans)
        (chooseJoint q s (-1) (by simp) tail.plans)

def sweepMass (P : Sweep (Plan l r)) (imag : Bool) (z : ℂ) (v : E) :=
  P.avg fun tail => tail.mass M imag z v

theorem step_mass (p : Path l b) (isY : Bool) (c : ℂ) (hc : ‖c‖ = 1)
    (P : Sweep (Plan b r)) (imag : Bool) (z : ℂ) (v : E) :
    sweepMass M (chooseStep p isY c hc P) imag z v =
      p.sample M (fun w =>
        sweepMass M P imag (update isY true (z*c)) (outcome isY true w) +
        sweepMass M P imag (update isY false (z*c)) (outcome isY false w))
          (prepare isY v) := by
  rw [Path.sample_sweep]
  simp only [sweepMass,chooseStep,Sweep.avg_bind,Sweep.avg,Plan.mass,Sweep.avg_add]

theorem joint_mass (p : Path l b) (s : Bool) (c : ℂ) (hc : ‖c‖ = 1)
    (P : Sweep (Plan b r)) (imag : Bool) (z : ℂ) (v : E) :
    sweepMass M (chooseJoint p s c hc P) imag z v =
      joint p M s (sweepMass M P imag) (z*c) v := by
  rw [chooseJoint]
  change (sweepMass M _ imag z v + sweepMass M _ imag z v)/2 = _
  rw [step_mass,step_mass,← mul_assoc z c]
  rfl

theorem Lab.plans_mass (L : Lab l r) (imag : Bool) :
    sweepMass M L.plans imag = L.mass M imag := by
  induction L with
  | finish hl => rfl
  | skip p tail ih =>
    funext z v
    rw [plans,step_mass,mul_one,ih]
    rfl
  | mark s p q tail ih =>
    funext z v
    rw [plans]
    change (sweepMass M _ imag z v + sweepMass M _ imag z v)/2 = _
    rw [joint_mass,joint_mass,mul_one,mul_neg_one,ih]
    rfl

theorem Bit.plans_mass (B : Bit T) :
    B.read M = sweepMass M B.setting.plans B.quadrature 1 M.e := by
  rw [B.setting.plans_mass,B.born]

#print axioms Lab.plans_mass
#print axioms Bit.plans_mass

end Spin
end QuantumLearning.Control
