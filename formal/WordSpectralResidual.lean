import WordSpectralParallel
import GatePairProducts

/-!
# A qubit carries the unused distinguishability
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.GatePair QuantumLearning.CombFactor
open scoped Kronecker

variable {n q d : Type} [Fintype n] [Fintype q] [Fintype d] {x y : Ket n} {u v : Ket q}

lemma of_norm {x : Ket n} (h : ‖x‖ = 1) : ⟪x,x⟫_ℂ = 1 := by
  rw [GatePair.self,h]
  simp

lemma to_norm {x : Ket n} (h : ⟪x,x⟫_ℂ = 1) : ‖x‖ = 1 := by
  have ht := congrArg Complex.re h
  rw [GatePair.self,Complex.ofReal_re,Complex.one_re] at ht
  nlinarith [norm_nonneg x]

lemma unit_tensor (h : ‖x‖ = 1) (k : ‖u‖ = 1) : ‖tensorKet x u‖ = 1 :=
  to_norm (by rw [tensor_inner,of_norm h,of_norm k,one_mul])

theorem residual {z w : ℂ} (h : ‖z‖ ≤ ‖w‖) :
    ∃ a b : Ket Bool, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ z = w * ⟪a,b⟫_ℂ := by
  let c := z/w
  have hc : ‖c‖ ≤ 1 := by
    by_cases hw : w = 0
    · simp [c,hw]
    rw [show c = z / w from rfl,norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hw)).mpr (by simpa)
  have hk : 0 ≤ 1-‖c‖^2 := by nlinarith [norm_nonneg c]
  refine ⟨qubit 1 0,qubit c (√(1-‖c‖^2)),to_norm ?_,to_norm ?_,?_⟩
  · rw [qubit_inner]; simp
  · rw [qubit_inner,Complex.conj_mul',Complex.conj_mul',Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),← Complex.ofReal_pow,← Complex.ofReal_pow,Real.sq_sqrt hk]
    push_cast
    ring
  · simp only [qubit_inner,map_one,one_mul,map_zero,zero_mul,add_zero,c]
    by_cases hw : w = 0
    · have hz : z = 0 := norm_le_zero_iff.mp (by simpa [hw] using h)
      simp [hz]
    rw [mul_div_cancel₀ _ hw]

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.of_norm
#print axioms QuantumLearning.WordSpectral.to_norm
#print axioms QuantumLearning.WordSpectral.unit_tensor
#print axioms QuantumLearning.WordSpectral.residual

