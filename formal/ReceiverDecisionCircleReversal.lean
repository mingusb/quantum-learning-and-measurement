import ReceiverDecisionCircleMajorant

/-!
# A constant orientation for each half and a right-angle rotation at the midpoint
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open QuantumLearning.Receiver.Grain

def orientations (u : ℂ) : Times → ℂ := fun i => if i.2 then u else Complex.I*u

theorem allowed_orientations {u : ℂ} (hu : ‖u‖ ≤ 1) (i : Times) : ‖orientations u i‖ ≤ 1 := by
  unfold orientations
  split
  · exact hu
  · rw [norm_mul,Complex.norm_I,one_mul]
    exact hu

theorem echo (u : ℂ) (x : Tape Times) : phase_sum (orientations u) x =
    ∑ i : Tick, quadrupole u (x (i,true) - x (i,false)) := by
  rw [phase_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  change quadrupole u (x (i,true)) + quadrupole (Complex.I*u) (x (i,false)) = _
  rw [right_angle]
  exact (map_sub (quadLinear u) _ _).symm

theorem cancels (u : ℂ) {x : Tape Times} (hx : x ∈ constantSky) :
    phase_sum (orientations u) x = 0 := by
  obtain ⟨v,rfl⟩ := hx
  rw [echo]
  apply Finset.sum_eq_zero
  intro i _
  change quadLinear u (weight i • v - weight i • v) = 0
  rw [sub_self,map_zero]

def oscillation (a : ℝ) : ℂ := ⟨-major * Real.sin a,-minor * Real.cos a⟩

theorem difference (a : ℝ) (i : Tick) :
    circular a (i,true)-circular a (i,false) =
      (2*weight i*Real.sin (turn i)) • oscillation a := by
  change weight i • orbitWave (a+turn i) - weight i • orbitWave (a-turn i) = _
  apply Complex.ext <;>
    simp only [orbitWave,oscillation,Complex.real_smul,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub] <;> ring

theorem paired_phase (u : ℂ) {x : Tape Times} (hx : x ∈ constantSky) (a : ℝ) :
    phase_sum (orientations u) (x+circular a) =
      oddMoment * quadrupole u (oscillation a) := by
  have he : phase_sum (orientations u) (x+circular a) =
      phase_sum (orientations u) x + phase_sum (orientations u) (circular a) := by
    rw [phase_sum,phase_sum,phase_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact map_add (quadLinear (orientations u i)) (x i) (circular a i)
  rw [he,cancels u hx,zero_add,echo,oddMoment,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [difference]
  exact map_smul (quadLinear u) _ _

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.allowed_orientations
#print axioms QuantumLearning.Receiver.Decision.echo
#print axioms QuantumLearning.Receiver.Decision.cancels
#print axioms QuantumLearning.Receiver.Decision.difference
#print axioms QuantumLearning.Receiver.Decision.paired_phase

