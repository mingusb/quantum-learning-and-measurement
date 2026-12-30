import CombFactorTrial
import CombFactorQuadratic

/-!
# The integrated quadratic on a linear space of rational trials

Polarization expresses all bilinear coefficients as linear combinations
of integrable test scores. The pointwise null implication survives
integration even when the prescribed Choi matrix is singular.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open MeasureTheory Real Module
open scoped Matrix.Norms.Elementwise

variable {E I : Type} [AddCommGroup E] [Module ℝ E] [Fintype I] [DecidableEq I]
    {F : Matrix I I ℂ} {J : ℂ → Matrix I I ℂ}
    {Z : E →ₗ[ℝ] (ℝ → Matrix I I ℂ)}

structure TrialData (κ : ℝ) (F : Matrix I I ℂ) (J : ℂ → Matrix I I ℂ)
    (Z : E →ₗ[ℝ] (ℝ → Matrix I I ℂ)) : Prop where
  pos : 0 < κ
  tester : F.PosSemidef
  continuous : ContinuousOn J boundary
  positive : ∀ z ∈ boundary, (J z).PosSemidef
  trials : ∀ v, Admissible (Z v)

def gramScore (κ : ℝ) (F : Matrix I I ℂ) (J : ℂ → Matrix I I ℂ)
    (Z : E →ₗ[ℝ] (ℝ → Matrix I I ℂ)) (v w : E) : ℝ :=
  (∫ x, gramTerm F (J (cayley κ x)) (Z v x) (Z w x)) / (2 * π)

def linearScore (κ : ℝ) (F : Matrix I I ℂ) (J : ℂ → Matrix I I ℂ)
    (Z : E →ₗ[ℝ] (ℝ → Matrix I I ℂ)) (v : E) : ℝ :=
  (∫ x, linearTerm F (J (cayley κ x)) (Z v x)) / (2 * π)

namespace TrialData
variable (h : TrialData κ F J Z)
include h

omit [Fintype I] [DecidableEq I] in
theorem atFrequency (x : ℝ) : (J (cayley κ x)).PosSemidef :=
  h.positive _ (mem_boundary.mpr (cayley_norm h.pos x))

omit [DecidableEq I] in
theorem score_integrable (v : E) :
    Integrable (fun x => dualPoint F (J (cayley κ x)) (Z v x)) :=
  dualPoint_integrable h.pos (h.trials v) F h.continuous

theorem gram_integrable (v w : E) :
    Integrable (fun x => gramTerm F (J (cayley κ x)) (Z v x) (Z w x)) := by
  have hi := (((h.score_integrable v).add (h.score_integrable w)).sub
    (h.score_integrable (v+w))).div_const 2
  apply hi.congr
  filter_upwards with x
  simp only [Pi.sub_apply, Pi.add_apply, map_add]
  exact (gramTerm_polarization h.tester (h.atFrequency x) _ _).symm

theorem linear_integrable (v : E) :
    Integrable (fun x => linearTerm F (J (cayley κ x)) (Z v x)) := by
  have hi := ((h.score_integrable v).add (h.gram_integrable v v)).div_const 2
  apply hi.congr
  filter_upwards with x
  rw [Pi.add_apply, dualPoint_parts h.tester (h.atFrequency x)]
  ring

theorem parts (v : E) :
    score κ F J (Z v) = 2 * linearScore κ F J Z v - gramScore κ F J Z v v := by
  simp only [score, linearScore, gramScore, dualPoint_parts h.tester (h.atFrequency _)]
  rw [integral_sub ((h.linear_integrable v).const_mul _) (h.gram_integrable v v),
    integral_const_mul]
  ring

theorem nonneg (v : E) : 0 ≤ gramScore κ F J Z v v :=
  div_nonneg (integral_nonneg (fun x => gramTerm_nonneg h.tester (h.atFrequency x) _))
    (by positivity)

theorem null (v : E) (hz : gramScore κ F J Z v v = 0) : linearScore κ F J Z v = 0 := by
  have hn := (div_eq_zero_iff.mp hz).resolve_right (by positivity : (2 : ℝ) * π ≠ 0)
  have he := (integral_eq_zero_iff_of_nonneg
    (fun x => gramTerm_nonneg h.tester (h.atFrequency x) _) (h.gram_integrable v v)).mp hn
  unfold linearScore
  apply div_eq_zero_iff.mpr
  left
  apply integral_eq_zero_of_ae
  filter_upwards [he] with x hx
  exact linearTerm_null h.tester (h.atFrequency x) _ hx

theorem symm (v w : E) : gramScore κ F J Z v w = gramScore κ F J Z w v := by
  unfold gramScore
  exact congrArg (· / (2*π)) (integral_congr_ae (Eventually.of_forall fun x =>
    gramTerm_symm h.tester (h.atFrequency x) _ _))

end TrialData
end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.TrialData.parts
#print axioms QuantumLearning.CombFactor.TrialData.null
