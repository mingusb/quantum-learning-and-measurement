import ReceiverSkySphere

/-!
# Physical angular sampling and model-based identifiability on a sphere
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

def percentage (μ : Measure Ω) (s : Set Ω) : ℝ := 100 * μ.real s / μ.real univ

theorem point_and_pattern (μ : Measure Ω) [NullSingletonClass μ] (hμ : 0 < μ.real univ)
    (d : Ω → Direction) (e : ℝ) (a : Ω) :
    percentage μ {a} = 0 ∧ percentage μ {b | identified e (d b)} = 100 := by
  refine ⟨?_,full_measure μ d e hμ⟩
  simp [percentage,measureReal_def]

theorem finite_points (μ : Measure Ω) [NullSingletonClass μ] {s : Set Ω} (hs : s.Finite) :
    percentage μ s = 0 := by
  rw [percentage,measureReal_def,hs.measure_zero μ]
  simp

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.point_and_pattern
#print axioms QuantumLearning.Receiver.Decision.Sky.finite_points

