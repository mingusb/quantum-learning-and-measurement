import ReceiverSkyQuarter

/-!
# The part of the crossing set unique to one of two histories
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory

variable (p q : Uniform.Run)

def exclusive (a : Circle) (r : ℝ) := _root_.rotation a ⁻¹' (p.meets r \ q.meets r)

lemma exclusive_ray (a : Circle) (r θ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ,θ) ∈ around (exclusive p q a r) ↔
      ρ ∈ Ioc (r / q.along a θ) (r / p.along a θ) := by
  change _root_.rotation a (Complex.polarCoord.symm (ρ,θ)) ∈ p.meets r \ q.meets r ↔ _
  rw [rotated_point,Set.mem_sdiff,Uniform.Run.meets,Uniform.Run.meets,
    Set.mem_preimage,Set.mem_preimage,reference_member,reference_member,not_le,map_smul,map_smul,
    norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,Set.mem_Ioc,
    le_div_iff₀ (p.along_pos a θ),div_lt_iff₀ (q.along_pos a θ),Uniform.Run.along,
    Uniform.Run.along,and_comm]

lemma exclusive_meas (a : Circle) (r : ℝ) : MeasurableSet (exclusive p q a r) :=
  ((p.meets_meas r).diff (q.meets_meas r)).preimage (_root_.rotation a).continuous.measurable

lemma exclusive_inside (a : Circle) (r : ℝ) : exclusive p q a r ⊆ impact r := by
  intro z hz
  change _root_.rotation a z ∈ p.meets r \ q.meets r at hz
  have he := impact_member.mp (p.enclosed r hz.1)
  rw [LinearIsometryEquiv.norm_map] at he
  exact impact_member.mpr he

lemma exclusive_section (a : Circle) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (∫ ρ in Ioi (0:ℝ), radial (exclusive p q a r) (ρ,θ)) =
      ∫ ρ in Ioc (r / q.along a θ) (r / p.along a θ), ρ := by
  let s := Ioc (r / q.along a θ) (r / p.along a θ)
  have sub : s ⊆ Ioi (0:ℝ) := fun _ ht => (div_pos hr (q.along_pos a θ)).trans ht.1
  have he : (∫ ρ in Ioi (0:ℝ), radial (exclusive p q a r) (ρ,θ)) =
      ∫ ρ in Ioi (0:ℝ), s.indicator id ρ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro ρ hρ
    have hh := exclusive_ray p q a r θ hρ
    by_cases hm : ρ ∈ s
    · exact (indicator_of_mem (hh.mpr hm) Prod.fst).trans (indicator_of_mem hm id).symm
    · exact (indicator_of_notMem (mt hh.mp hm) Prod.fst).trans (indicator_of_notMem hm id).symm
  rw [he,setIntegral_indicator (show MeasurableSet s from measurableSet_Ioc),
    inter_eq_self_of_subset_right sub]
  rfl
end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.exclusive_ray
#print axioms QuantumLearning.Receiver.Decision.Sky.exclusive_meas
#print axioms QuantumLearning.Receiver.Decision.Sky.exclusive_inside
#print axioms QuantumLearning.Receiver.Decision.Sky.exclusive_section
