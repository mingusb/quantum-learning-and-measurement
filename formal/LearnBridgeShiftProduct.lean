import LearnBridgeTransferSigns

/-!
# Independent signed shifts defeat every scalar product test
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace QuantumLearning.ProductTest.Sharp

variable {n : ℕ} {I : Type*} [DecidableEq I] [Fintype I] [AddGroup I]

def chain (I : Type*) [Fintype I] [AddGroup I] (n : ℕ) :
    Chain (fun _ : Fin n => X I) (fun _ => V I) :=
  fun _ => shift

def probes (I : Type*) [Fintype I] [DecidableEq I] [AddGroup I] (n : ℕ) :=
  fun _ : Fin n => flat (X I)

def score (v w : V I) (g : Fin n → X I → ℝ) :=
  (cube (probes I n)).avg (fun x => coefficient (chain I n) v w x * test g x)

theorem score_succ (v w : V I) (g : Fin (n+1) → X I → ℝ) :
    score v w g = score (output v (g 0)) w (fun i : Fin n => g i.succ) := by
  rw [score, score, cube_cons, Law.comm]
  apply Law.avg_congr
  intro y
  change (flat (X I)).avg _ = ⟪output v (g 0),run (chain I n) w y⟫ * _
  rw [output_inner, ← Law.right]
  apply Law.avg_congr
  intro x
  rw [coefficient, run_cons, test, Fin.prod_univ_succ]
  rw [show rest (chain I (n+1)) = chain I n from rfl]
  simp only [Fin.cons_zero, Fin.cons_succ, test, chain]
  ring

theorem score_bound (v w : V I) {g : Fin n → X I → ℝ} (hg : ∀ i x, |g i x| ≤ 1) :
    |score v w g| ≤ level I ^ n * ‖v‖ * ‖w‖ := by
  induction n generalizing v with
  | zero =>
    simp only [score, coefficient, run, test, Fin.prod_univ_zero, mul_one, Law.const,
      pow_zero, one_mul]
    exact abs_real_inner_le_norm _ _
  | succ n ih =>
    rw [score_succ]
    have h : 0 ≤ level I := level_pos.le
    refine (ih _ (fun i => hg i.succ)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left (output_bound v (hg 0)) (pow_nonneg h n)).trans_eq ?_
    rw [pow_succ, mul_assoc]

#print axioms score_succ
#print axioms score_bound

end QuantumLearning.ProductTest.Sharp
