import LearnBridgeEvolution

/-!
# Accessible control operators, acceptance maps, and the measurable test weight

The control path is specified in the interaction picture. An accepted
measurement can retain all of its Kraus labels in the output space.
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {M : Bath E a} {N : Bath F a} {K : Letters q} {J : Letters p}
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

structure Setting (H G : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  system : Bath H 1
  accept : H →L[ℂ] G
  small : ‖accept‖ ≤ 1

namespace Setting

variable (S : Setting H G)

def output (J : Letters n) (t : Times n) : G :=
  ((-Complex.I)^n) • S.accept (S.system.evolve J t)

theorem output_strong (J : Letters n) : StronglyMeasurable (S.output J) :=
  (S.accept.continuous.comp_stronglyMeasurable (S.system.evolve_strong J)).const_smul _

theorem output_bound (J : Letters n) (t : Times n) : ‖S.output J t‖ ≤ 1 := by
  rw [output, norm_smul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  refine (S.accept.le_of_opNorm_le S.small _).trans ?_
  rw [one_mul]
  exact (S.system.evolve_bound zero_le_one _ _).trans_eq (one_pow _)

def weight : Weight where
  eval := fun K J x => inner ℂ (S.output K x.1) (S.output J x.2)
  measurable := by
    intro q p K J
    have hc : Continuous (fun x : G × G => inner ℂ x.1 x.2) :=
      continuous_fst.inner continuous_snd
    exact (hc.comp_stronglyMeasurable
      (((S.output_strong K).comp_measurable measurable_fst).prodMk
        ((S.output_strong J).comp_measurable measurable_snd))).measurable
  bounded := by
    intro q p K J x
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul (S.output_bound K _)
      (S.output_bound J _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem weight_value (K : Letters q) (J : Letters p) (x : Times q × Times p) :
    S.weight.eval K J x = inner ℂ (S.output K x.1) (S.output J x.2) := rfl

end Setting

#print axioms Setting.output_strong
#print axioms Setting.output_bound
#print axioms Setting.weight

end QuantumLearning.Control
