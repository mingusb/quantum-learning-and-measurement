import ReceiverDecisionCircleHistory
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Reading the sign of each of the two existing phase shifts
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

/-- The two output amplitudes use the same real isometry in both settings.
The sign convention is fixed before the unknown angle is chosen. -/
def balanced : Readout Bool where
  a _ := 1/2
  b i := if i then 1/2 else -1/2
  c _ := 1/2
  d i := if i then 1/2 else -1/2
  complete x y := by rw [Fintype.sum_bool]; simp [intensity]; ring

theorem balanced_mass (t : ℝ) :
    prob balanced t true = (1+Real.sin (2*t))/2 ∧
    prob balanced t false = (1-Real.sin (2*t))/2 := by
  constructor <;> simp [prob,intensity,balanced,Real.sin_two_mul] <;>
    linear_combination (Real.sin_sq_add_cos_sq t)/2

def first (a : ℝ) := -(oddMoment*major)*Real.sin a
def second (a : ℝ) := -(oddMoment*minor)*Real.cos a

def signedReading {u : ℂ} (hu : ‖u‖ ≤ 1) :=
  tide_reading (allowed_orientations hu) balanced

theorem signed_prob {u : ℂ} (hu : ‖u‖ ≤ 1) {x : Tape Times}
    (hx : x ∈ constantSky) (a : ℝ) :
    (signedReading hu).law (x+circular a) =
      prob balanced (oddMoment * quadrupole u (oscillation a)) := by
  funext i
  change outcome (implement balanced) (rotated (phase_sum (orientations u) (x+circular a))) i = _
  rw [implemented,paired_phase u hx]

theorem physical_pair {u : ℂ} (hu : ‖u‖ ≤ 1) (he : u^2 = Complex.I)
    {x : Tape Times} (hx : x ∈ constantSky) (a : ℝ) :
    (signedReading (norm_one (α:=ℂ)).le).law (x+circular a) = prob balanced (first a) ∧
    (signedReading hu).law (x+circular a) = prob balanced (second a) := by
  rw [signed_prob _ hx,signed_prob _ hx]
  constructor <;> congr 1 <;>
    simp only [first,second,quadrupole,projection_cartesian,oscillation,he,one_pow,
      Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im] <;> ring

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.balanced_mass
#print axioms QuantumLearning.Receiver.Decision.Sky.signed_prob
#print axioms QuantumLearning.Receiver.Decision.Sky.physical_pair

