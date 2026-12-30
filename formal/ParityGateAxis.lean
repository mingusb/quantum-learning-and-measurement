import ParityGatePlates

/-!
# Hermiticity and normalization of the ordered measurement
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

lemma observable_left (i : Logical) : observable i leftKey =
    τ * ((if i = leftKey then 1 else 0) - (if i = rightKey then 1 else 0)) := by
  rw [← mul_unitCol observable leftKey i (),axis_left]
  rfl
lemma observable_right (i : Logical) : observable i rightKey =
    -(τ * ((if i = leftKey then 1 else 0) + (if i = rightKey then 1 else 0))) := by
  rw [← mul_unitCol observable rightKey i (),axis_right]
  rfl
lemma observable_other (i j : Logical) (hl : j ≠ leftKey) (hr : j ≠ rightKey) :
    observable i j = (bitSign (dark j):ℂ) * (if i = j then 1 else 0) := by
  rw [← mul_unitCol observable j i (),axis_other j hl hr]
  rfl

lemma observable_hermitian : observableᴴ = observable := by
  have hk : leftKey ≠ rightKey := by decide
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases hl : i = leftKey
  · subst i
    by_cases hg : j = leftKey
    · subst j
      simp [observable_left,hk]
    by_cases hd : j = rightKey
    · subst j
      simp [observable_left,observable_right,hk,Ne.symm hk]
    rw [observable_left,observable_other _ _ hg hd]
    simp [hg,hd,Ne.symm hg]
  by_cases hr : i = rightKey
  · subst i
    by_cases hg : j = leftKey
    · subst j
      simp [observable_left,observable_right,hk,Ne.symm hk]
    by_cases hd : j = rightKey
    · subst j
      simp [observable_right,Ne.symm hk]
    rw [observable_right,observable_other _ _ hg hd]
    simp [hg,hd,Ne.symm hd]
  rw [observable_other _ _ hl hr]
  by_cases hg : j = leftKey
  · subst j
    rw [observable_left]
    simp [hl,hr,Ne.symm hl]
  by_cases hd : j = rightKey
  · subst j
    rw [observable_right]
    simp [hl,hr,Ne.symm hr]
  rw [observable_other _ _ hg hd]
  by_cases he : i = j
  · subst j
    simp
  simp [he,Ne.symm he]

def signedMeter := decoder * observable * decoderᴴ

lemma meter_hermitian : signedMeterᴴ = signedMeter := by
  simp only [signedMeter,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    observable_hermitian,Matrix.mul_assoc]

lemma meter_iso : signedMeterᴴ * signedMeter = 1 := by
  rw [meter_hermitian]
  simp only [signedMeter,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc decoderᴴ decoder,decoder_unit,Matrix.one_mul,
    ← Matrix.mul_assoc observable observable,observable_square,Matrix.one_mul,decoder_complete]
end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.observable_left
#print axioms QuantumLearning.SwitchParity.observable_right
#print axioms QuantumLearning.SwitchParity.observable_other
#print axioms QuantumLearning.SwitchParity.observable_hermitian
#print axioms QuantumLearning.SwitchParity.meter_hermitian
#print axioms QuantumLearning.SwitchParity.meter_iso
