import WordSpectralOneInput

/-!
# Any pure input produces a convex combination in the relative eigenbasis
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory Real
variable {d n : Type} [Fintype n] [Fintype d]
  {Q T U V : Mat n} {p : d → ℝ} {x : d → n}


def weigh (M : Matrix n d ℂ) (i : n) := ∑ j, ‖M i j‖^2

omit [Fintype n] in
lemma weigh_pos (M : Matrix n d ℂ) (i : n) : 0 ≤ weigh M i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype n] in
lemma trace_weight (M : Matrix n d ℂ) (i : n) :
    (M*Mᴴ) i i = (weigh M i : ℂ) := by
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj',
    weigh,Complex.ofReal_sum,Complex.ofReal_pow]

variable [DecidableEq n] (P : Pair U V) (B : Matrix n d ℂ)

theorem weights_sum (h : ‖pureVec B‖ = 1) :
    ∑ i, weigh (P.basisᴴ * B) i = 1 := by
  have hk : ((P.basisᴴ * B) * (P.basisᴴ * B)ᴴ).trace = 1 := by
    rw [trace_mul_comm,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc P.basis,mul_eq_one_comm.mp P.unit,
      Matrix.one_mul,trace_mul_comm,input_trace B h]
  simp only [trace,diag_apply,trace_weight,← Complex.ofReal_sum,Complex.ofReal_eq_one] at hk
  exact hk

theorem coordinate_inner :
    ⟪pureKet B U,pureKet B (P.turn • V)⟫_ℂ =
       ∑ j, weigh (P.basisᴴ * B) j • P.e j := by
  have ht : Uᴴ * (P.turn • V) = P.basis * diagonal P.e * P.basisᴴ := by
    rw [← P.diag,Matrix.mul_assoc P.basis,Matrix.mul_assoc _ P.basis P.basisᴴ,
      mul_eq_one_comm.mp P.unit,Matrix.mul_one,← Matrix.mul_assoc,
      mul_eq_one_comm.mp P.unit,Matrix.one_mul]
  rw [pureKet_inner,Matrix.mul_assoc,ht,← Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,show P.basisᴴ * (B * Bᴴ) * P.basis = (P.basisᴴ * B) * (P.basisᴴ * B)ᴴ by
      rw [conjTranspose_mul,conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]]
  simp only [trace,diag_apply,Matrix.mul_diagonal,Complex.real_smul,trace_weight]

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.weigh_pos
#print axioms QuantumLearning.WordSpectral.trace_weight
#print axioms QuantumLearning.WordSpectral.weights_sum
#print axioms QuantumLearning.WordSpectral.coordinate_inner

