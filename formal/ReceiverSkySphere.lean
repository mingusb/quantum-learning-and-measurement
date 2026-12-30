import ReceiverSkyDecode

/-!
# Reconstructing the retarded quadrupole on a source-centred sphere
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

/-- Inclination cosine, azimuth of the line of nodes and a polarization basis.
The radius and the orbital elements apart from phase are held fixed. -/
structure Direction where
  q : ℝ
  bound : |q| ≤ 1
  node : ℝ
  frame : ℂ
  unit : ‖frame‖ = 1

def atDirection (e p : ℝ) (d : Direction) : Orbit :=
  { solar e p with aspect := d.q, phase := p-d.node }

def pattern (e p : ℝ) (d : Direction) (t : ℝ) :=
  d.frame * (atDirection e p d).incident t

def advance (d : Direction) (t : ℝ) := 2*rate*(t-50000)-2*d.node

def predict (r : Bool → ℝ) (d : Direction) (t : ℝ) :=
  let δ := advance d t
  d.frame * ((amplitude:ℂ) *
    (⟨(1+d.q^2)*(cosine r * Real.cos δ - sine r * Real.sin δ),
      2*d.q*(sine r * Real.cos δ + cosine r * Real.sin δ)⟩ : ℂ))

theorem angular_recovery (e p : ℝ) (d : Direction) (t : ℝ) :
    predict (record (middle e p)) d t = pattern e p d t := by
  have h : 2*(atDirection e p d).angle t = middle e p + advance d t := by
    simp only [atDirection,solar,Orbit.angle,middle,advance]
    ring
  simp only [predict,(recover _).1,(recover _).2,pattern,Orbit.retarded,
    Orbit.harmonic,h,Real.cos_add,Real.sin_add]
  rfl

def identified (e : ℝ) (d : Direction) : Prop := ∀ p p' : ℝ,
  record (middle e p) = record (middle e p') → ∀ t, pattern e p d t = pattern e p' d t

theorem all_directions (e : ℝ) (d : Direction) : identified e d := by
  intro p p' h t
  rw [← angular_recovery, ← angular_recovery,h]

open MeasureTheory

theorem full_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : Ω → Direction) (e : ℝ) (hμ : 0 < μ.real univ) :
    100 * μ.real {a | identified e (d a)} / μ.real univ = 100 := by
  have h : {a | identified e (d a)} = univ := Set.eq_univ_of_forall fun _ => all_directions _ _
  rw [h,mul_div_cancel_right₀ _ hμ.ne']

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.angular_recovery
#print axioms QuantumLearning.Receiver.Decision.Sky.all_directions
#print axioms QuantumLearning.Receiver.Decision.Sky.full_measure

