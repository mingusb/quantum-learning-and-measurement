import ReceiverSkyBudget

/-!
# One bit of the launch direction separates the two exclusive crossing sets
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory QuantumLearning.Tidal.Flow

def direction (P Q : Uniform.Run) : Set ℂ :=
  {z | ‖P.transport z‖ < ‖Q.transport z‖}

lemma direction_meas (P Q : Uniform.Run) : MeasurableSet (direction P Q) :=
  (isOpen_lt (P.transport.continuous_of_finiteDimensional.norm)
    (Q.transport.continuous_of_finiteDimensional.norm)).measurableSet

lemma direction_line (P Q : Uniform.Run) {a : ℝ} (ha : a ≠ 0) (z : ℂ) :
    a • z ∈ direction P Q ↔ z ∈ direction P Q := by
  simp only [direction,mem_ofPred_eq,map_smul,norm_smul]
  exact mul_lt_mul_iff_right₀ (norm_pos_iff.mpr ha)

lemma direction_contains (P Q : Uniform.Run) (r : ℝ) :
    P.meets r \ Q.meets r ⊆ direction P Q := by
  intro z hz
  exact lt_of_le_of_lt (P.meets_member.mp hz.1) (not_le.mp (mt Q.meets_member.mpr hz.2))

lemma direction_avoids (P Q : Uniform.Run) (r : ℝ) :
    Q.meets r \ P.meets r ⊆ (direction P Q)ᶜ := by
  intro z hz
  have h : ‖Q.transport z‖ < ‖P.transport z‖ := direction_contains Q P r hz
  exact h.not_gt

lemma orbit_sets {b : ℝ} (hb : smallKick b) (last p r : ℝ) :
    events last p r b true = (Uniform.experiment last p).meets r ∧
    events last p r b false = (Uniform.experiment last (p+π/2)).meets r := by
  constructor <;> simp [events,crossing_record _ hb]

lemma orbit_meas {b : ℝ} (hb : smallKick b) (last p r : ℝ) (i : Bool) :
    MeasurableSet (events last p r b i) ∧ events last p r b i ⊆ impact r := by
  rw [events,crossing_record _ hb]
  exact ⟨Uniform.Run.meets_meas _ r, Uniform.Run.enclosed _ r⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.direction_meas
#print axioms QuantumLearning.Receiver.Decision.Sky.direction_line
#print axioms QuantumLearning.Receiver.Decision.Sky.direction_contains
#print axioms QuantumLearning.Receiver.Decision.Sky.direction_avoids
#print axioms QuantumLearning.Receiver.Decision.Sky.orbit_sets
#print axioms QuantumLearning.Receiver.Decision.Sky.orbit_meas
