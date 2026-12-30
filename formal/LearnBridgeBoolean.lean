import LearnBridgeEquiprobable

/-!
# Exact second moments of independent uniform signs
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace QuantumLearning.ProductTest.Sharp

def pm (b : Bool) : ℝ := if b then 1 else -1

theorem pm_abs (b : Bool) : |pm b| = 1 := by cases b <;> simp [pm]

theorem pm_sq (b : Bool) : pm b ^ 2 = 1 := by cases b <;> norm_num [pm]

theorem pm_not (b : Bool) : pm (!b) = -pm b := by cases b <;> simp [pm]

variable {I : Type*} [DecidableEq I] [Fintype I]

def toggle (i : I) (s : I → Bool) (j : I) : Bool :=
  if j = i then !(s j) else s j

def flipAt (i : I) : Equiv.Perm (I → Bool) :=
  Function.Involutive.toPerm (toggle i) (by
    intro s
    funext j
    by_cases h : j = i <;> simp [toggle, h])

theorem ortho (i j : I) :
    (flat (I → Bool)).avg (fun s => pm (s i) * pm (s j)) =
      if i = j then 1 else 0 := by
  let P := flat (I → Bool)
  by_cases h : i = j
  · subst j
    simp_rw [← sq, pm_sq]
    simp only [Law.const, ite_true]
  rw [ite_eq_right h]
  let f := fun s : I → Bool => pm (s i) * pm (s j)
  have hf (s : I → Bool) : f (flipAt i s) = -1 * f s := by
    change pm (toggle i s i) * pm (toggle i s j) = _
    simp [toggle, Ne.symm h, f, pm_not]
  have hh := flat_perm (flipAt i) f
  simp_rw [hf, Law.left] at hh
  change P.avg f = 0
  linarith only [hh]

theorem boolean_square (c : I → ℝ) :
    (flat (I → Bool)).avg (fun s => (∑ i, pm (s i) * c i)^2) = ∑ i, (c i)^2 := by
  let P := flat (I → Bool)
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Law.sum_avg]
  refine sum_congr rfl fun i _ => ?_
  rw [Law.sum_avg]
  have he (j : I) : P.avg (fun s => pm (s i) * c i * (pm (s j) * c j)) =
      (if i = j then c i * c i else 0) := by
    simp_rw [mul_mul_mul_comm (pm _) (c i) (pm _), Law.right]
    unfold P
    rw [ortho]
    by_cases h : i = j <;> simp [h]
  change ∑ j, P.avg (fun s => pm (s i) * c i * (pm (s j) * c j)) = _
  simp_rw [he]
  simp

#print axioms ortho
#print axioms boolean_square

end QuantumLearning.ProductTest.Sharp
