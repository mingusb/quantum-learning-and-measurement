import LearnBridgeSignedNorm

/-!
# Signed observable of a binary readout
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
namespace Setting
variable (S : Setting H G)

theorem output_full (J : Letters n) (x : Times n) :
    S.output J x = S.accept (S.system.full.output J x) := by
  rw [output,output,map_smul]
  rfl

def signed : Weight where
  eval K J x := 2*S.weight.eval K J x - S.system.full.weight.eval K J x
  measurable K J :=
    (measurable_const.mul (S.weight.measurable _ _)).sub (S.system.full.weight.measurable _ _)
  bounded K J x := by
    rw [weight_value,weight_value,S.output_full,S.output_full]
    exact (signed_inner S.small _ _).trans ((mul_le_mul
      (S.system.full.output_bound _ _) (S.system.full.output_bound _ _) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _))

theorem signed_term (ha : 0 < a) (T : ℝ) (M : Bath E a) (K : Letters q) (J : Letters p) :
    S.signed.term T M K J =
      2*S.weight.term T M K J - S.system.full.weight.term T M K J := by
  rw [Weight.term,Weight.term,Weight.term,← integral_const_mul,
    ← integral_sub ((S.weight.term_integrable ha M K J T).const_mul 2)
      (S.system.full.weight.term_integrable ha M K J T)]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro x
  dsimp [signed]
  ring

theorem signed_layer (ha : 0 < a) (T : ℝ) (M : Bath E a) (n : ℕ) :
    S.signed.layer T M n =
      2*S.weight.layer T M n - S.system.full.weight.layer T M n := by
  simp only [Weight.layer,Weight.entries,signed_term S ha,sum_sub_distrib,← Finset.mul_sum]

theorem signed_response (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) :
    S.signed.response T M = 2*(S.born T M : ℂ) - 1 := by
  rw [S.born_response ha hT,← full_response S.system M ha T]
  have h := (S.weight.summable ha hT M).mul_left 2
  rw [Weight.response,Weight.response,Weight.response,← tsum_mul_left,
    ← h.tsum_sub (S.system.full.weight.summable ha hT M)]
  simp_rw [S.signed_layer ha]

#print axioms signed_term
#print axioms signed_response

end Setting
end QuantumLearning.Control
