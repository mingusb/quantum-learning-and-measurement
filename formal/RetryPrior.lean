import RetryCompile

/-! # Normalization at the uniform input and the pooled success probability -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

open scoped Kronecker

open Pooled
variable {n q : ℕ} {J : Type} [Fintype J]

lemma prep_valid : Instrument (U:=fun _ : Unit => Port) (fun _ => seedᵀ) := by
  have h := congrArg Matrix.transpose seed_pure
  simp only [transpose_mul,conjTranspose_transpose,transpose_one] at h
  simpa only [Instrument,Fintype.sum_unique,transpose_conjTranspose] using h

lemma prep_ket (z : Answers n) :
    ket (fresh n * seedᵀ) z = (1/2:ℂ)^n • seed := by
  ext i j
  simp [ket,fresh,Matrix.mul_apply]

theorem implement (F : Substitution n J) (C : Circuit n (Answers n))
    (h : Circuit.fits emptyHold C q) :
    ∃ p : Law n, Run q p ∧ ∀ z f, pay p z f =
      (1/4:ℝ)^n * Circuit.val F noise z C seed f := by
  obtain ⟨p,hp,he⟩ := compile F C (fresh n * seedᵀ) h
  refine ⟨p,?_,?_⟩
  · have H := Laboratory.update (L:=fun _ : Unit => Port) (p:=fun _ => p)
      (fun _ => seedᵀ) prep_valid (fun _ => hp)
    simpa only [Run,Fintype.sum_unique] using H
  intro z f
  rw [he,prep_ket,Circuit.val_scale,map_pow]
  norm_num [Complex.normSq_div]

def scoreAt (m : ℕ) (z g : Answers n) : ℝ := if errors g z ≤ m then 1 else 0

lemma within_eq (p : Law n) (m : ℕ) :
    within p m = ∑ z, pay p z (scoreAt m z) := by
  unfold within average pay scoreAt
  exact Finset.sum_comm

lemma prior_total (n : ℕ) (b : ℝ) :
    (∑ _ : Answers n, (1/4:ℝ)^n * b) = b := by
  have hh : Fintype.card (Answers n) = 4^n := by simp [Answers,Label]
  simp only [Finset.sum_const,Finset.card_univ,hh,nsmul_eq_mul]
  push_cast
  rw [← mul_assoc,← mul_pow]
  norm_num

theorem implement_above (F : Substitution n J) (C : Circuit n (Answers n))
    (h : Circuit.fits emptyHold C q) (m : ℕ) (b : ℝ)
    (hv : ∀ z, b < Circuit.val F noise z C seed (scoreAt m z)) :
    ∃ p : Law n, Run q p ∧ b < within p m := by
  obtain ⟨p,hp,he⟩ := implement F C h
  refine ⟨p,hp,?_⟩
  rw [within_eq,← prior_total n b]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro z _
  rw [he]
  exact mul_lt_mul_of_pos_left (hv z) (by positivity)

theorem implement_atLeast (F : Substitution n J) (C : Circuit n (Answers n))
    (h : Circuit.fits emptyHold C q) (m : ℕ) (b : ℝ)
    (hv : ∀ z, b ≤ Circuit.val F noise z C seed (scoreAt m z)) :
    ∃ p : Law n, Run q p ∧ b ≤ within p m := by
  obtain ⟨p,hp,he⟩ := implement F C h
  refine ⟨p,hp,?_⟩
  rw [within_eq,← prior_total n b]
  apply Finset.sum_le_sum
  intro z _
  rw [he]
  exact mul_le_mul_of_nonneg_left (hv z) (by positivity)

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.implement
#print axioms QuantumLearning.GateTetra.Retry.implement_above
#print axioms QuantumLearning.GateTetra.Retry.implement_atLeast
