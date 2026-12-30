import LearnBridgeSweep

/-!
# Explicit finite sampling law for deterministic gate schedules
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

def Path.sweep : {l r : ℝ} → Path l r → Sweep Clock
  | _, _, .pulse _ j hx => .draw (lottery j hx) fun g => .fixed (.fixed j g)
  | _, _, .append (b := b) p q =>
      p.sweep.bind fun P => q.sweep.bind fun Q => .fixed (.splice b P Q)

theorem Path.sample_sweep (p : Path l r) (f : Q E → ℝ) (v : Q E) :
    p.sample M f v = p.sweep.avg (fun P => f (P.run M l r v)) := by
  induction p generalizing f v with
  | pulse hl j hx => simp only [sample,sweep,Sweep.avg,Clock.fixed_run M hl]
  | append p q hp hq =>
    rw [sample,hp,sweep,Sweep.avg_bind]
    simp_rw [hq,Sweep.avg_bind,Sweep.avg,Clock.splice_run _ _ M p.ordered q.ordered]

def prepare (isY : Bool) : E →L[ℂ] Q E := if isY then prepX else prepZ

def outcome (isY positive : Bool) (v : Q E) :=
  if isY then y positive v else if positive then v.fst else v.snd

def update (isY positive : Bool) (z : ℂ) :=
  if isY && !positive then -z else z

inductive Plan : ℝ → ℝ → Type where
  | finish {l r : ℝ} (hl : l ≤ r) : Plan l r
  | step {l b r : ℝ} (hl : l ≤ b) (c : Clock) (isY : Bool)
      (factor : ℂ) (unit : ‖factor‖ = 1) (tail : Plan b r) : Plan l r

theorem Plan.ordered (P : Plan l r) : l ≤ r := by
  induction P with
  | finish h => exact h
  | step hl _ _ _ _ _ ih => exact hl.trans ih

def Plan.mass (M : Bath E a) (imag : Bool) : {l r : ℝ} → Plan l r → ℂ → E → ℝ
  | _, _, .finish _, z, v => coin imag z * ‖v‖^2
  | l, _, .step (b := b) _ c isY a _ tail, z, v =>
      let w := c.run M l b (prepare isY v)
      tail.mass M imag (update isY true (z*a)) (outcome isY true w) +
      tail.mass M imag (update isY false (z*a)) (outcome isY false w)

#print axioms Path.sample_sweep
#print axioms Plan.ordered

end Spin
end QuantumLearning.Control
