import DustFocusOptics

/-!
# The backward matrix weight and its differential equation
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

variable {T t : ℝ} {S : Mat} {K L : ℝ → Mat} (p : Path T S K)

theorem normalized_axes (h : t ∈ Icc 0 T) :
    p.J t * axes p t * (p.J t)ᵀ = 1 := by
  unfold axes
  rw [← mul_assoc,cancelR (p.regular t h),one_mul,← transpose_mul,cancelR (p.regular t h),
    transpose_one]

theorem H_final : H p T = 0 := by simp [H,future]

theorem H_cont (ht : 0 ≤ T) : ContinuousOn (H p) (Icc 0 T) :=
  ((J_cont p).mul (future_cont p ht)).mul (trpMap.continuous.comp_continuousOn (J_cont p))

theorem H_deriv (h : t ∈ Ioo 0 T) :
    HasDerivAt (H p) (C p t * H p t + H p t * C p t - 1) t := by
  have hx := Ioo_subset_Icc_self h
  have d := p.velocity t hx
  have e := (d.fun_mul (future_rate p h)).fun_mul (trp_rate d)
  convert e using 1 <;> try rfl
  rw [add_mul,mul_neg,neg_mul,normalized_axes p hx,← apply_C p hx,transpose_mul,symmetric p hx]
  unfold H
  noncomm_ring

variable (q : Path T S L)
def D (s : ℝ) := C q s - C p s

theorem D_initial : D p q 0 = 0 := by simp [D,initial_C]

theorem D_symm (h : t ∈ Icc 0 T) : (D p q t)ᵀ = D p q t := by
  unfold D
  rw [transpose_sub,symmetric p h,symmetric q h]

theorem D_cont : ContinuousOn (D p q) (Icc 0 T) := (C_cont q).sub (C_cont p)

theorem D_deriv (h : t ∈ Icc 0 T) :
    HasDerivAt (D p q) ((L t-K t) - C p t*D p q t - D p q t*C p t - D p q t*D p q t) t := by
  convert (riccati q h).sub (riccati p h) using 1 <;> try rfl
  unfold D
  noncomm_ring

end QuantumLearning.Receiver.Grain.Focus

#print axioms QuantumLearning.Receiver.Grain.Focus.normalized_axes
#print axioms QuantumLearning.Receiver.Grain.Focus.H_final
#print axioms QuantumLearning.Receiver.Grain.Focus.H_cont
#print axioms QuantumLearning.Receiver.Grain.Focus.H_deriv
#print axioms QuantumLearning.Receiver.Grain.Focus.D_initial
#print axioms QuantumLearning.Receiver.Grain.Focus.D_symm
#print axioms QuantumLearning.Receiver.Grain.Focus.D_cont
#print axioms QuantumLearning.Receiver.Grain.Focus.D_deriv

