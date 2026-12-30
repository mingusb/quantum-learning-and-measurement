import ParityGateDistribution

/-!
# Exact recovery of the parity with a single coherent control
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

def direct (i : Label) := (pair i).1 * (pair i).2
def reverse (i : Label) := (pair i).2 * (pair i).1

lemma branch_unit (i : Label) : (direct i)ᴴ * direct i = 1 := by
  obtain ⟨ha,hb⟩ := unitary i
  rw [direct,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (pair i).1ᴴ,
    ha,Matrix.one_mul,hb]

lemma branch_sign (i : Label) : reverse i = (sign i:ℂ) • direct i := by
  rw [reverse,direct,commutation,sign]
  split <;> simp

def arm (A : Label → G) (a : List Label) := (a.map A).prod

lemma arms_sign (a : List Label) :
    arm reverse a = ((a.map sign).prod:ℂ) • arm direct a := by
  induction a with
  | nil => simp [arm]
  | cons i a ih =>
    simp only [arm,List.map_cons,List.prod_cons,Complex.ofReal_mul] at *
    rw [ih,branch_sign,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

lemma arms_unit (a : List Label) : (arm direct a)ᴴ * arm direct a = 1 := by
  induction a with
  | nil => simp [arm]
  | cons i a ih =>
    change (direct i * arm direct a)ᴴ * (direct i * arm direct a) = _
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (direct i)ᴴ,branch_unit,
      Matrix.one_mul,ih]

variable {n : ℕ}

/-- One preparation and one readout of the same control contribute 1/2. -/
def switchPort (a : Assignment n) (j : Bool) : G :=
  (1/2:ℂ) • (arm direct (List.ofFn a) + (bitSign j:ℂ) • arm reverse (List.ofFn a))

theorem switch_amplitude (a : Assignment n) (j : Bool) :
    switchPort a j = if truth a = bitSign j then arm direct (List.ofFn a) else 0 := by
  have he : ((List.ofFn a).map sign).prod = truth a := by rw [List.map_ofFn,List.prod_ofFn]; rfl
  rw [switchPort,arms_sign,he,smul_smul]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (abs_truth a) with h|h <;>
    cases j <;> norm_num [h,bitSign] <;> module

theorem switch_exact (a : Assignment n) (j : Bool) :
    (switchPort a j)ᴴ * switchPort a j = if truth a = bitSign j then 1 else 0 := by
  rw [switch_amplitude]
  split
  · exact arms_unit _
  simp

theorem switch_no_error (a : Assignment n) :
    ∃ j, bitSign j = truth a ∧ (switchPort a j)ᴴ*switchPort a j=1 ∧ switchPort a (!j) = 0 := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (abs_truth a) with h|h
  · exact ⟨false,by norm_num [bitSign,h],by rw [switch_exact]; norm_num [bitSign,h],
      by rw [switch_amplitude]; norm_num [bitSign,h]⟩
  exact ⟨true,by norm_num [bitSign,h],by rw [switch_exact]; norm_num [bitSign,h],
    by rw [switch_amplitude]; norm_num [bitSign,h]⟩

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.branch_unit
#print axioms QuantumLearning.SwitchParity.branch_sign
#print axioms QuantumLearning.SwitchParity.arms_sign
#print axioms QuantumLearning.SwitchParity.arms_unit
#print axioms QuantumLearning.SwitchParity.switch_amplitude
#print axioms QuantumLearning.SwitchParity.switch_exact
#print axioms QuantumLearning.SwitchParity.switch_no_error
