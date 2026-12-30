import ReceiverDecisionSampling

/-!
# Programming the receiver directly from the same field in SI units
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def programme : (ℝ → ℂ) →ₗ[ℝ] Tape Index where
  toFun f := WithLp.toLp 1 fun i =>
    actionScale (mass/2) diameter reduced (seconds i) • f (epoch i)
  map_add' f h := by
    apply PiLp.ext
    intro i
    simp only [Pi.add_apply,PiLp.add_apply,smul_add]
  map_smul' r f := by
    apply PiLp.ext
    intro i
    simp only [Pi.smul_apply,PiLp.smul_apply,RingHom.id_apply]
    exact smul_comm _ _ _

theorem recover_field (f : ℝ → ℂ) (i : Index) :
    fieldAt (mass/2) diameter reduced seconds i (programme f) = f (epoch i) := by
  change (actionScale (mass/2) diameter reduced (seconds i))⁻¹ •
    (actionScale (mass/2) diameter reduced (seconds i) • f (epoch i)) = _
  rw [inv_smul_smul₀ (scale_pos i).ne']

theorem programme_earth : programme Grain.earth = earth := by
  apply PiLp.ext
  intro i
  change actionScale (mass/2) diameter reduced (seconds i) • Grain.earth (epoch i) = _
  rw [← sampled_value,← incident,fieldAt,smul_inv_smul₀ (scale_pos i).ne']

theorem scaled_background (z : ℂ) :
    programme (fun _ => (1/(10:ℝ)^70) • z) = background template unitAction z := by
  apply PiLp.ext
  intro i
  change actionScale (mass/2) diameter reduced (seconds i) • ((1/(10:ℝ)^70) • z) =
    (unitAction*coeff i.2) • z
  rw [smul_smul,physical_coefficient]

theorem offset_exact (x : Tape Index) :
    x ∈ offsetSpace ↔ ∃ z : ℂ, programme (fun _ => z) = x := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,scaled_background z⟩
  rintro ⟨z,rfl⟩
  refine ⟨(10^70:ℝ) • z,?_⟩
  rw [← scaled_background,one_div]
  simp only [inv_smul_smul₀ (by norm_num : (10^70:ℝ) ≠ 0)]

open Grain.Field.Samples

def stored := interpolate (curve Row.earth)
theorem csv_to_receiver : programme stored = earth := by
  rw [stored,same_exposure,programme_earth]

end QuantumLearning.Receiver.Decision.Confined

#print axioms QuantumLearning.Receiver.Decision.Confined.recover_field
#print axioms QuantumLearning.Receiver.Decision.Confined.programme_earth
#print axioms QuantumLearning.Receiver.Decision.Confined.scaled_background
#print axioms QuantumLearning.Receiver.Decision.Confined.offset_exact
#print axioms QuantumLearning.Receiver.Decision.Confined.csv_to_receiver

