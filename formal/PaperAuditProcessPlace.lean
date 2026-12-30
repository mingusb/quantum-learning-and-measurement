import PaperAuditProcessSlack

/-!
# Moving one effect between two output labels
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

variable [DecidableEq L]

def place (i : L) (Y : Mat D) : Mat (D × L) :=
  blockDiagonal (fun j => if j = i then Y else 0)

omit [Fintype D] [DecidableEq D] [Fintype L] in
lemma place_block (i j : L) (Y : Mat D) :
    (place i Y).blockDiag j = if j = i then Y else 0 := by
  simp [place]

omit [DecidableEq D] in
lemma place_pair (R : Mat (D × L)) (i : L) (Y : Mat D) :
    rp R (place i Y) = rp (R.blockDiag i) Y := by
  unfold rp
  congr 1
  rw [Matrix.trace, Fintype.sum_prod_type, Matrix.trace]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single i]
  · simp [Matrix.diag, Matrix.mul_apply, place, Fintype.sum_prod_type,
      blockDiagonal_apply, blockDiag_apply]
  · intro j _ hn
    simp [Matrix.diag, Matrix.mul_apply, place, Fintype.sum_prod_type,
      blockDiagonal_apply, hn]
  · simp

omit [DecidableEq D] in
lemma place_score (A : L → Mat D) (i : L) (Y : Mat D) :
    score A (place i Y).blockDiag = rp (A i) Y := by
  simp [score, place_block, apply_ite (rp _)]

lemma place_slack (A : L → Mat D) (i : L) (Y : Mat D) (c : ℝ) :
    slack A c (place i Y) = c * rp 1 Y - rp (A i) Y := by
  change c * (∑ j, rp 1 ((place i Y).blockDiag j)) - score A (place i Y).blockDiag = _
  rw [place_score]
  simp [place_block, apply_ite (rp _)]

lemma place_difference (i j : L) (Y : Mat D) :
    place i Y - place j Y ∈ slab L V := by
  intro P _
  simp [blockDiag_sub, place_block, rp, mul_sub, trace_sub, sum_sub_distrib, mul_ite, apply_ite Matrix.trace, apply_ite Complex.re]

#print axioms place_pair
#print axioms place_score
#print axioms place_slack
#print axioms place_difference
end QuantumLearning.ProcessReading
