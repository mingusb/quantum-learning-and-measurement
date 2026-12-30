import LearnBridgeJointKet
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini conversion of a measured pair of ordered ket integrals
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

open UniformSpace
open scoped TensorProduct ComplexConjugate

theorem integral_inner_left {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [CompleteSpace E] {u : X → E} (hu : Integrable u μ) (v : E) :
    ∫ x, inner ℂ (u x) v ∂μ = inner ℂ (∫ x, u x ∂μ) v := by
  rw [← inner_conj_symm, ← integral_inner hu, ← integral_conj]
  simp only [inner_conj_symm]

theorem pair_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [CompleteSpace E]
    {u : X → E} {v : Y → E} {s : Set X} {t : Set Y} {f : X × Y → ℂ}
    (hu : IntegrableOn u s μ) (hv : IntegrableOn v t ν)
    (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν))
    (he : ∀ z, inner ℂ (u z.1) (v z.2) = f z) :
    inner ℂ (∫ x in s, u x ∂μ) (∫ y in t, v y ∂ν) =
      ∫ z in s ×ˢ t, f z ∂μ.prod ν := by
  rw [setIntegral_prod _ hf, ← integral_inner_left hu]
  simp_rw [← he, integral_inner hv]

namespace Setting
variable (S : Setting H G)

theorem word_pair (ha : 0 < a) (T : ℝ) (M : Bath E a) (K : Letters q) (J : Letters p) :
    inner ℂ (S.word T M K) (S.word T M J) = S.weight.term T M K J :=
  pair_integral (S.ket_integrable ha.le T M K) (S.ket_integrable ha.le T M J)
    (S.weight.term_integrable ha M K J T) (S.ket_pair M K J)

def vectorLayer (T : ℝ) (M : Bath E a) (n : ℕ) :=
  ∑ J : Letters n, S.word T M J

theorem layer_pair (ha : 0 < a) (T : ℝ) (M : Bath E a) (q p : ℕ) :
    inner ℂ (S.vectorLayer T M q) (S.vectorLayer T M p) = S.weight.entries T M q p := by
  simp only [vectorLayer, sum_inner, inner_sum, S.word_pair ha, Weight.entries]
  rw [sum_comm]

theorem vectorLayer_bound (ha : 0 ≤ a) (hT : 0 ≤ T) (M : Bath E a) (n : ℕ) :
    ‖S.vectorLayer T M n‖ ≤ majorant 1 (3*a*T) n := by
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun J _ => S.word_bound ha hT M J)).trans_eq ?_)
  rw [sum_const, card_univ, list_count, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    majorant, one_mul, ← mul_div_assoc, ← mul_pow]
  ring

end Setting

#print axioms Setting.word_pair
#print axioms Setting.layer_pair

end QuantumLearning.Control
