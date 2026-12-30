import LearnBridgeSpinTerminal

/-!
# Purifying a predetermined sequence of laboratory slots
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

open Register

structure Rack where
  H : Type
  G : Type
  [normH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℂ H]
  [completeH : CompleteSpace H]
  [normG : NormedAddCommGroup G]
  [innerG : InnerProductSpace ℂ G]
  system : Bath H 1
  read : ℂ → H →L[ℂ] G
  contract : ∀ z, ‖z‖ = 1 → ‖read z‖ ≤ 1

attribute [instance] Rack.normH Rack.innerH Rack.completeH Rack.normG Rack.innerG

theorem update_unit (isY positive : Bool) {z c : ℂ} (hz : ‖z‖ = 1) (hc : ‖c‖ = 1) :
    ‖update isY positive (z*c)‖ = 1 := by
  rw [update]
  split <;> simp [hz,hc]

def Rack.coin (imag : Bool) : Rack where
  H := ℂ
  G := ℂ
  system := stopped
  read := terminal imag
  contract _ h := terminal_bound imag h

def Rack.insert (R : Rack) (b : ℝ) (C : Clock) (isY : Bool) (c : ℂ) (hc : ‖c‖ = 1) :
    Rack where
  H := Q R.H
  G := Q R.G
  system := expand R.system C isY b
  read z := switch isY (R.read (update isY true (z*c))) (R.read (update isY false (z*c)))
  contract _ hz := switch_bound _ (R.contract _ (update_unit _ _ hz hc))
    (R.contract _ (update_unit _ _ hz hc))

def Plan.purify (imag : Bool) : {l r : ℝ} → Plan l r → Rack
  | _, _, .finish _ => Rack.coin imag
  | _, _, .step (b := b) _ C isY c hc tail => (tail.purify imag).insert b C isY c hc

def Rack.run (R : Rack) (M : Bath E a) (l r : ℝ) (z : ℂ) (v : E) :=
  Register.run R.system (R.read z) M l r v

theorem Rack.insert_run [CompleteSpace E] (R : Rack) (C : Clock)
    (isY : Bool) (c : ℂ) (hc : ‖c‖ = 1) (M : Bath E a) (hl : l ≤ b) (hr : b ≤ r)
    (z : ℂ) (v : E) :
    (R.insert b C isY c hc).run M l r z v =
      R.run M b r (update isY true (z*c)) (outcome isY true (C.run M l b (prepare isY v))) +
      R.run M b r (update isY false (z*c)) (outcome isY false (C.run M l b (prepare isY v))) :=
  switch_run R.system C isY (R.read _) (R.read _) M hl hr v

theorem Plan.purifies [CompleteSpace E] (P : Plan l r) (imag : Bool) (M : Bath E a)
    {z : ℂ} (hz : ‖z‖ = 1) (v : E) :
    (P.purify imag).run M l r z v = P.mass M imag z v := by
  induction P generalizing v z with
  | finish _ => exact terminal_run imag M _ _ hz v
  | step hl C isY c hc tail ih =>
    rw [purify,Rack.insert_run _ _ _ _ _ _ hl tail.ordered,ih (update_unit _ _ hz hc),
      ih (update_unit _ _ hz hc),mass]

#print axioms Rack.insert_run
#print axioms Plan.purifies

end Spin
end QuantumLearning.Control
