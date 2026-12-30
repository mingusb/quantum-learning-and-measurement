import ReceiverDecisionSpectrum

/-!
# The sharp bound on energy for all allowed separations
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def energy (μ : ℝ) (x E : ℂ) := -(μ/2)*quadrupole x E

theorem interaction (μ : ℝ) (x E : ℂ) :
    energy μ x E = -(μ/2) * (x.re * (tide E x).re + x.im * (tide E x).im) := by
  rw [energy,quadrupole,projection_cartesian,(tide_entries E x).1,(tide_entries E x).2]
  simp only [sq,Complex.mul_re,Complex.mul_im]
  ring

theorem turn_energy (μ : ℝ) (x E : ℂ) :
    energy μ (Complex.I*x) E = -energy μ x E := by
  rw [energy,energy,right_angle,mul_neg]

lemma difference (μ : ℝ) (x E F : ℂ) :
    energy μ x E - energy μ x F = energy μ x (E-F) := by
  simp only [energy,quadrupole,projection,mul_sub,Complex.sub_re]

lemma energy_limit {μ b : ℝ} (hm : 0 ≤ μ) {x : ℂ} (hx : ‖x‖ ≤ b) (E F : ℂ) :
    |energy μ x E - energy μ x F| ≤ μ*b^2/2 * ‖E-F‖ := by
  rw [difference,energy,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ μ/2)]
  calc
    _ ≤ μ/2 * ‖conj (x^2)*(E-F)‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
      (by positivity)
    _ = μ/2 * (‖x‖^2 * ‖E-F‖) := by rw [norm_mul,Complex.norm_conj,norm_pow]
    _ ≤ μ/2 * (b^2 * ‖E-F‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hx 2) (norm_nonneg _)) (by positivity)
    _ = _ := by ring

lemma aligned (E : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ b μ : ℝ, energy μ (b • u) E = -(μ*b^2/2 * ‖E‖) := by
  obtain ⟨u,hu,he,_,_⟩ := axes E
  refine ⟨u,hu,fun b μ => ?_⟩
  have h : conj (u^2)*u^2 = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,norm_pow,hu]
    simp
  have hq : conj ((b • u)^2) * E = ((b^2 * ‖E‖:ℝ):ℂ) := by
    conv_lhs => rw [he]
    simp only [Complex.real_smul,mul_pow,map_mul,map_pow,Complex.conj_ofReal,
      Complex.ofReal_mul,Complex.ofReal_pow]
    rw [map_pow] at h
    linear_combination ((b:ℂ)^2*(‖E‖:ℂ)) * h
  rw [energy,quadrupole,projection,hq,Complex.ofReal_re]
  ring

theorem maximum_energy {μ b : ℝ} (hm : 0 ≤ μ) (hb : 0 ≤ b) (E F : ℂ) :
    IsGreatest {v | ∃ x : ℂ, ‖x‖ ≤ b ∧ v = |energy μ x E - energy μ x F|}
      (μ*b^2/2 * ‖E-F‖) := by
  obtain ⟨u,hu,h⟩ := aligned (E-F)
  refine ⟨⟨b • u,?_,?_⟩,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,hu,mul_one]
  · rw [difference,h,abs_neg,abs_of_nonneg (by positivity)]
  rintro v ⟨x,hx,rfl⟩
  exact energy_limit hm hx E F

end QuantumLearning.Receiver.Decision.Confined

#print axioms QuantumLearning.Receiver.Decision.Confined.interaction
#print axioms QuantumLearning.Receiver.Decision.Confined.turn_energy
#print axioms QuantumLearning.Receiver.Decision.Confined.difference
#print axioms QuantumLearning.Receiver.Decision.Confined.energy_limit
#print axioms QuantumLearning.Receiver.Decision.Confined.aligned
#print axioms QuantumLearning.Receiver.Decision.Confined.maximum_energy

