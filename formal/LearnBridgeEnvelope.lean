import LearnBridgeConservation

/-!
# Measurable scalar modulation of a bath field
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series Volterra Mesh ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x a : ℝ} {m n k : ℕ}
variable {M : Bath E a} {f : ℝ → ℝ} {j : Fin 3} {l r T : ℝ}

def Envelope (f : ℝ → ℝ) := Measurable f ∧ ∀ t, |f t| ≤ 1

def weighted (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) (t : ℝ) :=
  (f t : ℂ) • M.field j t

def generator (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) (t : ℝ) :=
  (-Complex.I) • weighted M j f t

omit [CompleteSpace E] in
theorem weighted_generator (M : Bath E a) (j : Fin 3) (hf : Envelope f) :
    Generator (weighted M j f) a := by
  constructor
  · exact (Complex.continuous_ofReal.comp_stronglyMeasurable hf.1.stronglyMeasurable).smul
      (M.bochner j)
  intro t
  rw [weighted, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf.2 t)).trans (M.bound _ _)

omit [CompleteSpace E] in
theorem generator_limited (M : Bath E a) (j : Fin 3) (hf : Envelope f) :
    Generator (generator M j f) a := by
  have h := weighted_generator M j hf
  constructor
  · exact (stronglyMeasurable_const (b := -Complex.I)).smul h.measurable
  intro t
  rw [generator, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact h.limited t

theorem field_star (M : Bath E a) (j : Fin 3) (t : ℝ) : star (M.field j t) = M.field j t := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, M.hermitian]

theorem weighted_star (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) (t : ℝ) :
    star (weighted M j f t) = weighted M j f t := by
  rw [weighted, star_smul, field_star, Complex.star_def, Complex.conj_ofReal]

theorem generator_skew (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) :
    Skew (generator M j f) := by
  intro t
  rw [generator, star_smul, weighted_star, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
    neg_smul, neg_neg]

#print axioms weighted_generator
#print axioms generator_skew

end QuantumLearning.Control.Probe
