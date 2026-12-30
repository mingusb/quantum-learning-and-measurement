import LearnBridgePulseBoxComplex

/-!
# Uniform pulse rectangle estimate for every ordered pair of bath words
-/

open Finset MeasureTheory
open scoped ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Rectangle
open Series Probe Volterra Mesh ProductTest
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m d p q : ℕ} {a b T δ R : ℝ}
    {M : Bath E a} {N : Bath F a} {J : Letters n} {s : Fin n → Bool}
    {g : Fin n → ℝ → ℝ} {r : Cells n m}

variable {u : Fin n → ℝ → ℂ}

theorem filtered (M : Bath E a) (N : Bath F a) (J : Letters n)
    (ha : 0 ≤ a) (ht : 0 < T) (hm : 0 < m) (hr : Function.Injective r)
    (hs : Compatible s r) (hu : allowed u) :
    ‖∫ x in box T r, (amp (M.couplings J) M.e M.e x - amp (N.couplings J) N.e N.e x) *
      ∏ i, u i (x i)‖ ≤ 2^n * price T M N n m := by
  refine combine hu r T _ (fun g hg => ?_)
    (fun _ hg => real_bound M N J ha ht hm hr hs hg)
  have eq : tested M J g - tested N J g = (fun x =>
      (amp (M.couplings J) M.e M.e x - amp (N.couplings J) N.e N.e x) * (test g x:ℂ)) := by
    funext x
    simp only [Pi.sub_apply,tested,sub_mul]
  rw [← eq]
  exact (tested_integrable M J hg T r).sub (tested_integrable N J hg T r)

def constant (a T : ℝ) (n : ℕ) := 2^n * (4 + envelope a T n)

theorem rectangle (M : Bath E a) (N : Bath F a) (K : Letters q) (J : Letters p)
    (ha : 0 ≤ a) (ht : 0 < T) (hm : 0 < m) {r : Cells (q+p) m}
    (hr : Function.Injective r) (ho : Ordered (branchOrder q p) r)
    {u : Fin (q+p) → ℝ → ℂ} (hu : allowed u) :
    ‖∫ x in box T r, (M.moment K J (splitTimes q p x) - N.moment K J (splitTimes q p x)) *
      ∏ i, u i (x i)‖ ≤
      constant a T (q+p) * (oneBit T M N + step T m ^ (q+p+2)) := by
  simp_rw [M.moment_amp,N.moment_amp]
  refine (filtered M N (matrixOrder K J) ha ht hm hr (branch_compatible ho) hu).trans ?_
  have hδ := oneBit_nonneg T M N
  have hx := step_pos ht hm
  have hc := envelope_nn a ht (q+p)
  rw [constant,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [price,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by norm_num)) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ) hc)

#print axioms filtered
#print axioms rectangle

end Rectangle
end Spin
end QuantumLearning.Control
