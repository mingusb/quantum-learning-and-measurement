import ParityGateSandwich
import ParityGateSelection
import ParityGatePrice

/-!
# Tensoring the signed inequality through its positive components
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {n : ℕ}

def bitSign (k : Bool) : ℝ := if k then -1 else 1
lemma abs_bit (k : Bool) : |bitSign k| = 1 := by cases k <;> norm_num [bitSign]

def part (k : Bool) : Mat Space :=
  (1/2:ℂ) • (if k then upper-contrast else upper+contrast)

lemma part_pos (k : Bool) : (part k).PosSemidef := by
  cases k
  · exact upper_plus.smul (by simp : (0:ℂ) ≤ 1/2)
  exact upper_minus.smul (by simp : (0:ℂ) ≤ 1/2)

lemma parts : ∑ k, part k = upper := by
  simp only [Fintype.sum_bool,part,ite_true,ite_false,Bool.false_eq_true]
  module

lemma contrast_parts : ∑ k, bitSign k • part k = contrast := by
  simp only [Fintype.sum_bool,part,bitSign,ite_true,ite_false,Bool.false_eq_true,
    neg_smul,one_smul]
  module

lemma sum_rp {J R : Type} [Fintype J] [Fintype R] (T : Mat J) (A : R → Mat J) :
    rp T (∑ r, A r) = ∑ r, rp T (A r) := by
  simp only [rp,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]

lemma tensor_sum {R : Type} [Fintype R] (A : Fin n → R → Mat Space) :
    Stream.tensor (fun i => ∑ j, A i j) =
      ∑ k : Fin n → R, Stream.tensor (fun i => A i (k i)) := by
  ext x y
  simp only [Matrix.sum_apply,Stream.tensor_apply]
  exact Fintype.prod_sum (κ:=fun _ : Fin n => R) (fun i j => A i j (x i) (y i))

lemma tensor_score {R : Type} [Fintype R] (A : Fin n → R → Mat Space)
    (w : Fin n → R → ℝ) (T : Mat (ListSpace n)) :
    rp T (Stream.tensor fun i => ∑ j, w i j • A i j) =
      ∑ k : Fin n → R, (∏ i, w i (k i))*rp T (Stream.tensor fun i => A i (k i)) := by
  rw [tensor_sum (fun i j => w i j • A i j),sum_rp]
  apply Finset.sum_congr rfl
  intro k _
  rw [Stream.tensor_smul (fun i => w i (k i)) (fun i => A i (k i)),rp_smul]

theorem tensor_sandwich {T : Mat (ListSpace n)} (h : T.PosSemidef) :
    |rp T (Stream.tensor (fun _ : Fin n => contrast))| ≤
      rp T (Stream.tensor (fun _ : Fin n => upper)) := by
  have e := tensor_score (n:=n) (fun _ => part) (fun _ => bitSign) T
  simp only [contrast_parts] at e
  rw [e,← parts,tensor_sum (fun _ : Fin n => part),sum_rp]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  have hp : (Stream.tensor (fun i => part (k i))).PosSemidef :=
    Stream.tensor_psd (fun i => part_pos (k i))
  simp only [abs_mul,Finset.abs_prod,abs_bit,Finset.prod_const_one,one_mul,
    abs_of_nonneg (rp_nonneg h hp),le_refl]

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.abs_bit
#print axioms QuantumLearning.SwitchParity.part_pos
#print axioms QuantumLearning.SwitchParity.parts
#print axioms QuantumLearning.SwitchParity.contrast_parts
#print axioms QuantumLearning.SwitchParity.sum_rp
#print axioms QuantumLearning.SwitchParity.tensor_sum
#print axioms QuantumLearning.SwitchParity.tensor_score
#print axioms QuantumLearning.SwitchParity.tensor_sandwich
