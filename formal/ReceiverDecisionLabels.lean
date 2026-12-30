import ReceiverDecisionBasis

/-!
# The two physical energies in the internal configuration basis
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def frequency (μ b hbar : ℝ) (u E : ℂ) := μ*b^2/(2*hbar)*quadrupole u E

def labelEnergy (μ b hbar : ℝ) (u E : ℂ) :=
  two ((energy μ (b • u) E / hbar : ℝ):ℂ) 0 0
    ((energy μ (Complex.I*(b • u)) E / hbar : ℝ):ℂ)

lemma physical_scale (b : ℝ) (u E : ℂ) :
    quadrupole (b • u) E = b^2 * quadrupole u E := by
  rw [quadrupole,quadrupole,projection_cartesian,projection_cartesian,
    Complex.real_smul,mul_pow,← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

lemma diagonal (μ b hbar : ℝ) (u E : ℂ) :
    labelEnergy μ b hbar u E =
      two (-(frequency μ b hbar u E:ℂ)) 0 0 (frequency μ b hbar u E:ℂ) := by
  have he : energy μ (b • u) E / hbar = -frequency μ b hbar u E := by
    rw [energy,physical_scale,frequency]
    ring
  rw [labelEnergy,turn_energy,neg_div,he,neg_neg,Complex.ofReal_neg]

theorem label_change (μ b hbar : ℝ) (u E : ℂ) (v : Qubit) :
    labelEnergy μ b hbar u E (splitter v) =
      splitter (generator (frequency μ b hbar u E) v) := by
  rw [diagonal]
  generalize frequency μ b hbar u E = r
  change two _ _ _ _ (encode v) = encode (generator r v)
  apply qubit_ext <;> simp only [encode,two_apply,ket_zero,ket_one,gen_apply]
  · linear_combination ((r:ℂ)*half*v 0) * (-Complex.I_sq)
  linear_combination ((r:ℂ)*half*v 0) * Complex.I_sq

theorem label_solution (μ b hbar : ℝ) (u E : ℂ) (a t : ℝ) :
    let r := frequency μ b hbar u E
    HasDerivAt (fun s => splitter (rotated (a+r*s)))
      (velocity (labelEnergy μ b hbar u E) (splitter (rotated (a+r*t)))) t := by
  dsimp only
  rw [velocity,label_change,← map_smul]
  let M := splitter.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  exact M.hasFDerivAt.comp_hasDerivAt t (pulse_derivative a (frequency μ b hbar u E) t)

end QuantumLearning.Receiver.Decision.Confined

#print axioms QuantumLearning.Receiver.Decision.Confined.physical_scale
#print axioms QuantumLearning.Receiver.Decision.Confined.diagonal
#print axioms QuantumLearning.Receiver.Decision.Confined.label_change
#print axioms QuantumLearning.Receiver.Decision.Confined.label_solution

