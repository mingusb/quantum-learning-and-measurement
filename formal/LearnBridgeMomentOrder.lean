import LearnBridgeMicroscopic
import LearnBridgeTwoSimplexes

/-!
# A pair of time-ordered lists as one matrix coefficient
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def matrixOrder (K : Letters q) (J : Letters p) : Letters (q+p) :=
  Fin.append K (fun i => J i.rev)

namespace Bath

variable (M : Bath E a) (K : Letters q) (J : Letters p)

theorem split_insertions (x : Times (q+p)) :
    M.insertions (matrixOrder K J) x =
      M.insertions K (splitTimes q p x).1 ++ (M.insertions J (splitTimes q p x).2).reverse := by
  unfold insertions
  rw [← reverse_ofFn, ← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := q) (n := p)).surjective i
  cases i with
  | inl i =>
    simp only [finSumFinEquiv_apply_left, matrixOrder, Fin.append_left, split_left]
  | inr i =>
    simp only [finSumFinEquiv_apply_right, matrixOrder, Fin.append_right, split_right,
      Fin.rev_rev]

theorem moment_amp (x : Times (q+p)) :
    M.moment K J (splitTimes q p x) =
      amp (M.couplings (matrixOrder K J)) M.e M.e x := by
  rw [amp, M.ofFn_act, M.split_insertions, List.foldr_append, List.foldr_reverse, M.transfer]
  rfl

theorem moment_norm (ha : 0 ≤ a) (x : Times q × Times p) :
    ‖M.moment K J x‖ ≤ a^(q+p) := by
  obtain ⟨t,rfl⟩ := (splitTimes q p).surjective x
  rw [M.moment_amp]
  exact amp_size ha (M.couplings_limited _) M.unit.le M.unit.le _

theorem moment_measurable (ha : 0 < a) : Measurable (M.moment K J) := by
  have he : M.moment K J =
      amp (M.couplings (matrixOrder K J)) M.e M.e ∘ (splitTimes q p).symm := by
    funext x
    simpa using M.moment_amp K J ((splitTimes q p).symm x)
  rw [he]
  exact (amp_measurable ha (M.couplings_limited _) (M.couplings_strong _) _ _).comp
    (splitTimes q p).symm.measurable

end Bath

#print axioms Bath.moment_amp
#print axioms Bath.moment_norm
#print axioms Bath.moment_measurable

end QuantumLearning.Control
