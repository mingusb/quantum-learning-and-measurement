import CombFactorDevice
import CombFactorPhysicalStep

/-!
# Embedding the explicit schedule in the general device class

The empty memory is a singleton. After each exposure the new flag
is retained as a spectator, so the exact isometry acts independently
on each history of older flags.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

abbrev privateMemory : List Port → Register
  | [] => trivialReg
  | p :: P => pairReg (history (p :: P)) (flags (p :: P))

def unpackMemory : (P : List Port) → privateMemory P ≃ history P × flags P
  | [] => ⟨fun _ => ((),()), fun _ => (), fun _ => rfl, fun _ => rfl⟩
  | _ :: _ => Equiv.refl _

def splitInput (p : Port) (P : List Port) :
    (p.input × privateMemory P) ≃ flags P × (p.input × history P) where
  toFun x := ((unpackMemory P x.2).2,x.1,(unpackMemory P x.2).1)
  invFun y := (y.2.1,(unpackMemory P).symm (y.2.2,y.1))
  left_inv := fun x => by simp
  right_inv := fun y => by simp

def splitOutput (p : Port) (P : List Port) :
    (p.output × privateMemory (p :: P)) ≃ flags P × ((p.output × history (p :: P)) × Bool) where
  toFun x := (x.2.2.2,(x.1,x.2.1),x.2.2.1)
  invFun y := (y.2.1.1,y.2.1.2,y.2.2,y.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

variable {p : Port}

def flagged (κ : ℝ) (u : TimedTurn p P) :
    Update (p.input × privateMemory P) (p.output × privateMemory (p :: P)) :=
  (u.update κ).idle (splitInput p P) (splitOutput p P)

theorem flagged_built (κ : ℝ) (u : TimedTurn p P) :
    Built (pairReg p.input (privateMemory P)) (pairReg p.output (privateMemory (p :: P)))
      (flagged κ u) := by
  let A := pairReg p.input (history P)
  let B := pairReg (pairReg p.output (history (p :: P))) (⟨Bool⟩ : Register)
  have h : Built A B (u.update κ) := Built.exposure (u.exposed κ)
  exact @Built.idle A B (pairReg p.input (privateMemory P))
    (pairReg p.output (privateMemory (p :: P))) (flags P)
    (u.update κ) h (splitInput p P) (splitOutput p P)

def Apparatus.process (κ : ℝ) : {P : List Port} → Apparatus P → Process P (privateMemory P)
  | _, .start => .start
  | _, .add p pre u => .add p _ (pre.process κ) (flagged κ u)

theorem Apparatus.physical (d : Apparatus P) (κ : ℝ) : (d.process κ).Physical := by
  induction d with
  | start => trivial
  | add p pre u ih => exact ⟨ih,flagged_built κ u⟩

def Apparatus.device (d : Apparatus P) (κ : ℝ) : Device P :=
  ⟨privateMemory P, d.process κ, d.physical κ⟩

def Update.atPoint {A B : Type} [Fintype A] (u : Update A B) (κ : ℝ) (z : ℂ) : Matrix B A ℂ :=
  if z = 1 then u.rest else u.active (edge (frequency κ z))

theorem Process.output_add (p : Port) (D : Register) (pre : Process P R)
    (u : Update (p.input × R) (p.output × D)) (κ : ℝ) (z : ℂ) :
    (Process.add p D pre u).output κ z =
      assemble (pre.output κ z) (u.atPoint κ z) := by
  by_cases h : z = 1 <;> simp [output, Update.atPoint, active, rest, h]

theorem flagged_point (κ : ℝ) (u : TimedTurn p P) (z : ℂ) :
    (flagged κ u).atPoint κ z = withIdle (splitInput p P) (splitOutput p P) (u.full κ z) := by
  by_cases h : z = 1
  · rw [Update.atPoint, ite_eq_left h, h]
    rfl
  · rw [Update.atPoint, ite_eq_right h, LiveGate.full, ite_eq_right h]
    change withIdle (splitInput p P) (splitOutput p P) ((u.update κ).active (edge (frequency κ z))) = _
    rw [LiveGate.update_edge]

theorem flagged_entry (κ : ℝ) (u : TimedTurn p P) (z : ℂ)
    (a : p.input) (b : p.output) (d : history (p :: P)) (e : Bool) (f : flags P)
    (r : history P) (k : flags P) :
    (flagged κ u).atPoint κ z (b,d,e,f) (a,(unpackMemory P).symm (r,k)) =
      if f = k then u.full κ z ((b,d),e) (a,r) else 0 := by
  rw [flagged_point]
  simp [withIdle, carry, splitInput, splitOutput, Matrix.one_apply]

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.Apparatus.physical
#print axioms QuantumLearning.CombFactor.flagged_entry

