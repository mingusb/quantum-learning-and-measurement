import LearnBridgeLottery
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Qubit coupled to an arbitrary complex Hilbert space
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Fin 4}

abbrev Q (E : Type*) := WithLp 2 (E × E)

def first : Q E →L[ℂ] E := WithLp.fstL 2 ℂ E E
def second : Q E →L[ℂ] E := WithLp.sndL 2 ℂ E E

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def join (U W : V →L[ℂ] E) : V →L[ℂ] Q E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp (U.prod W)

theorem fst_join (U W : V →L[ℂ] E) (v : V) : (join U W v).fst = U v := rfl

theorem snd_join (U W : V →L[ℂ] E) (v : V) : (join U W v).snd = W v := rfl

theorem fst_apply (z : Q E) : first z = z.fst := rfl
theorem snd_apply (z : Q E) : second z = z.snd := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
theorem ext {v w : Q E} (h₁ : v.fst = w.fst) (h₂ : v.snd = w.snd) : v = w :=
  (WithLp.equiv 2 (E × E)).injective (Prod.ext h₁ h₂)

theorem inner_apply (v w : Q E) :
    inner ℂ v w = inner ℂ v.fst w.fst + inner ℂ v.snd w.snd := rfl

def diag (U V : Op E) : Op (Q E) := join (U.comp first) (V.comp second)

theorem fst_diag (U V : Op E) (v : Q E) : (diag U V v).fst = U v.fst := rfl
theorem snd_diag (U V : Op E) (v : Q E) : (diag U V v).snd = V v.snd := rfl

theorem diag_bound {U V : Op E} (hc : 0 ≤ a) (hU : ‖U‖ ≤ a) (hV : ‖V‖ ≤ a) :
    ‖diag U V‖ ≤ a := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2, fst_diag, snd_diag, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  refine add_le_add ?_ ?_
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hU (norm_nonneg _))) _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((V.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hV (norm_nonneg _))) _

#print axioms diag_bound

end QuantumLearning.Control.Spin
