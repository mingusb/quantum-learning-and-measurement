import ParityGateBlock

/-!
# The two order inequalities for one labelled pair
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

lemma plus_formula :
    upper + contrast = (1/8:ℂ) •
      (pureChoi raysP + pureChoi ix + pureChoi ix + block (Real.sqrt 2+1) (Real.sqrt 2-1)) := by
  rw [upper,signed_dyads,block]
  push_cast
  module

lemma minus_formula :
    upper - contrast = (1/8:ℂ) •
      (pureChoi raysM + pureChoi zy + pureChoi zy + block (Real.sqrt 2-1) (Real.sqrt 2+1)) := by
  rw [upper,signed_dyads,block]
  push_cast
  module

lemma nnscale {t : ℝ} (ht : 0 ≤ t) : (0:ℂ) ≤ t := by exact_mod_cast ht

lemma eighth : (0:ℂ) ≤ 1/8 := by simp

theorem upper_plus : (upper + contrast).PosSemidef := by
  rw [plus_formula]
  exact ((((pure_pos _).add (pure_pos _)).add (pure_pos _)).add
    (block_pos factors.1 factors.2)).smul eighth

theorem upper_minus : (upper - contrast).PosSemidef := by
  rw [minus_formula]
  exact ((((pure_pos _).add (pure_pos _)).add (pure_pos _)).add
    (block_pos ((mul_comm _ _).trans factors.1) (by positivity))).smul eighth

theorem upper_pos : upper.PosSemidef := by
  have h : (1/2:ℂ) • ((upper + contrast) + (upper - contrast)) = upper := by module
  exact h ▸ (upper_plus.add upper_minus).smul (by simp : (0:ℂ) ≤ 1/2)

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.plus_formula
#print axioms QuantumLearning.SwitchParity.minus_formula
#print axioms QuantumLearning.SwitchParity.nnscale
#print axioms QuantumLearning.SwitchParity.eighth
#print axioms QuantumLearning.SwitchParity.upper_plus
#print axioms QuantumLearning.SwitchParity.upper_minus
#print axioms QuantumLearning.SwitchParity.upper_pos
