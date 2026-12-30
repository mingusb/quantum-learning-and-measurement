import OrderSplit

/-!
# A normalized preparation with a prescribed diagonal total
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

open QuantumLearning.CombFactor

variable {n : Type} [Fintype n] [DecidableEq n]
def Prepared (v : n → ℂ) := (∑ i, conj (v i)*v i) = 1

theorem matrix_normal (M : Mat n) (p : M.PosSemidef) (ht : M.trace = 1)
    (hd : ∀ i j, i ≠ j → M i j = 0) :
    ∃ v : n → ℂ, Prepared v ∧ (diagonal v)ᴴ * diagonal v = M := by
  classical
  let v := fun i => (Real.sqrt (M i i).re : ℂ)
  have h (i : n) : conj (v i)*v i = M i i := by
    have hi : 0 ≤ (M i i).re ∧ 0 = (M i i).im := Complex.nonneg_iff.mp p.diag_nonneg
    rw [show v i = (Real.sqrt (M i i).re:ℂ) from rfl,
      Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt hi.1]
    exact Complex.ext rfl hi.2
  refine ⟨v,?_,?_⟩
  · rw [Prepared]
    simp_rw [h]
    exact ht
  · ext i j
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    by_cases e : i = j
    · subst j
      rw [diagonal_apply_eq]
      exact h i
    · rw [diagonal_apply_ne _ e, hd i j e]

theorem norm_fixed {a b c : ℝ} {t : ℂ} (q : Slice a b c ‖t‖) :
    (shape false a b c t).trace = 1 := by
  rw [← trace_layers, layer_form,trace_diagonal,Fin.sum_univ_four]
  simp only [Matrix.cons_val]
  have ht := congrArg (fun x : ℝ => (x:ℂ)) q.trace
  push_cast at ht
  linear_combination 2*ht

theorem choose_first {F : CM} (hs : F ∈ fixSet) :
    ∃ v : PairIx → ℂ, Prepared v ∧ (diagonal v)ᴴ * diagonal v = layers F := by
  obtain ⟨a,b,c,t,q,rfl⟩ := hs
  apply matrix_normal
  · exact Matrix.posSemidef_sum _ (fun z _ => (slice_complex q).submatrix (place z))
  · rw [trace_layers]
    exact norm_fixed q
  · intro i j ne
    rw [layer_form]
    exact diagonal_apply_ne _ ne

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.matrix_normal
#print axioms Phase.ThreeCalls.norm_fixed
#print axioms Phase.ThreeCalls.choose_first

