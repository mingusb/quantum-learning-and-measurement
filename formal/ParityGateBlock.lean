import ParityGateSigned
import ParityGateTrace

/-!
# Positive matrices dominating either sign of the gate contrast
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

def b : ℝ := (2+Real.sqrt 2)/4
def upper : Mat Space :=
  (1/8:ℂ) • ((1/2:ℂ) • pureChoi raysP + (1/2:ℂ) • pureChoi raysM +
    pureChoi ix + pureChoi zy + (Real.sqrt 2:ℂ) • (pureChoi xi + pureChoi yz) -
    cross xi yz - cross yz xi)
def earlier : Mat Port :=
  (1/8:ℂ) • ((1+(Real.sqrt 2:ℂ)) • (pureChoi (wire X) + pureChoi (wire Y)) +
    pureChoi (wire 1) + pureChoi (wire Z))

def block (s t : ℝ) := (s:ℂ) • pureChoi xi + (t:ℂ) • pureChoi yz - cross xi yz - cross yz xi

lemma one_block {s t : ℝ} (h : s*t=1) :
    block s t = (t:ℂ) • pureChoi ((s:ℂ) • xi - yz) := by
  have he : (s:ℂ)*t=1 := by exact_mod_cast h
  ext i j
  simp only [block,pureChoi,cross_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,star_sub,star_mul,
    Complex.star_def,Complex.conj_ofReal]
  linear_combination (-s*xi i*conj (xi j)+xi i*conj (yz j)+yz i*conj (xi j))*he

lemma price_pos : 0 < b := by unfold b; positivity

lemma factors : (Real.sqrt 2+1)*(Real.sqrt 2-1) = 1 ∧ 0 ≤ Real.sqrt 2-1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  exact ⟨by linarith,by nlinarith only [h,Real.sqrt_nonneg 2]⟩

lemma block_pos {s t : ℝ} (h : s*t=1) (ht : 0 ≤ t) : (block s t).PosSemidef := by
  rw [one_block h]
  exact (pure_pos _).smul (show (0:ℂ) ≤ t by exact_mod_cast ht)

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.one_block
#print axioms QuantumLearning.SwitchParity.price_pos
#print axioms QuantumLearning.SwitchParity.factors
#print axioms QuantumLearning.SwitchParity.block_pos
