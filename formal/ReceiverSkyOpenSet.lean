import ReceiverSkyStrict

/-!
# A strict length gap changes the contact decision on a set of positive area
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory

def witnessSet (p q : Uniform.Run) (r : ℝ) :=
  {x : ℂ | ‖p.transport x‖ < r ∧ r < ‖q.transport x‖}

theorem witness_open (p q : Uniform.Run) (r : ℝ) : IsOpen (witnessSet p q r) :=
  (isOpen_lt p.transport.continuous_of_finiteDimensional.norm continuous_const).inter
    (isOpen_lt continuous_const q.transport.continuous_of_finiteDimensional.norm)

theorem witness_nonempty {p q : Uniform.Run} {r : ℝ} (hr : 0 < r)
    {z : ℂ} (h : ‖p.endpoint z‖ < ‖q.endpoint z‖) :
    (witnessSet p q r).Nonempty := by
  have hu : 0 < ‖p.endpoint z‖+‖q.endpoint z‖ :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) ((norm_nonneg _).trans_lt h)
  let s := 2*r/(‖p.endpoint z‖+‖q.endpoint z‖)
  have hs : 0 < s := by unfold s; positivity
  refine ⟨s • z,?_⟩
  change ‖p.transport _‖ < r ∧ r < ‖q.transport _‖
  rw [map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hs,
    p.transport_apply,q.transport_apply]
  unfold s
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ hu,lt_div_iff₀ hu]
  constructor <;> linarith only [mul_lt_mul_of_pos_left h hr]

theorem witness_in {p q : Uniform.Run} {r : ℝ} :
    witnessSet p q r ⊆ p.meets r \ q.meets r := by
  intro x hx
  exact ⟨p.meets_member.mpr hx.1.le,fun h => hx.2.not_ge (q.meets_member.mp h)⟩

theorem positive_difference {p q : Uniform.Run} {r : ℝ} (hr : 0 < r)
    {z : ℂ} (h : ‖p.endpoint z‖ < ‖q.endpoint z‖) :
    0 < volume (p.meets r \ q.meets r) :=
  lt_of_lt_of_le ((witness_open p q r).measure_pos volume (witness_nonempty hr h))
    (measure_mono witness_in)

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.witness_open
#print axioms QuantumLearning.Receiver.Decision.Sky.witness_nonempty
#print axioms QuantumLearning.Receiver.Decision.Sky.witness_in
#print axioms QuantumLearning.Receiver.Decision.Sky.positive_difference
