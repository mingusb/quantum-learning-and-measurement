import DustFocusLaw

/-!
# Strict positive definiteness of the integrated weight before the comparison time
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

variable {T t : ℝ} {S : Mat} {K L : ℝ → Mat} (p : Path T S K)

theorem future_symmetric (ht : t ∈ Icc 0 T) : (future p t)ᵀ = future p t := by
  have h := trpMap.intervalIntegral_comp_comm (axes_integral p ht)
  have e (u : ℝ) : trpMap (axes p u) = axes p u := by
    change (axes p u)ᵀ = axes p u
    rw [axes,transpose_mul,transpose_transpose]
  exact h.symm.trans (intervalIntegral.integral_congr (fun u _ => e u))

theorem self_adjoint (ht : t ∈ Icc 0 T) : (H p t).IsHermitian := by
  unfold IsHermitian H
  rw [conjTranspose_eq_transpose_of_trivial,transpose_mul,transpose_mul,
    transpose_transpose,future_symmetric p ht,mul_assoc]

theorem positive_weight (ht : t ∈ Ico 0 T) : (H p t).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨self_adjoint p (Ico_subset_Icc_self ht),?_⟩
  intro x hx
  let e : Fin 2 → ℝ := ![1,0]
  have he : e ⬝ᵥ e = 1 := by simp [dotProduct,Fin.sum_univ_two,e]
  have h : vecMulVec x e ≠ 0 := by
    intro h'
    apply hx
    ext i
    have hi := congrArg (fun A : Mat => A i 0) h'
    simpa [vecMulVec,e] using hi
  have ha := strictly_weighted p ht h
  rw [transpose_vecMulVec,vecMulVec_mul_vecMulVec,he,one_smul,mul_vecMulVec,
    trace_vecMulVec,dotProduct_comm] at ha
  simpa using ha

end QuantumLearning.Receiver.Grain.Focus

#print axioms QuantumLearning.Receiver.Grain.Focus.future_symmetric
#print axioms QuantumLearning.Receiver.Grain.Focus.self_adjoint
#print axioms QuantumLearning.Receiver.Grain.Focus.positive_weight

