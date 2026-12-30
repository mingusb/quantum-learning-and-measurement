import ResetBridgePriorConfidence
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

open Finset
variable {k : ℕ}

structure Criterion (D : Type) [Fintype D] [DecidableEq D] where
  gap : Mat D → Mat D → ℝ
  symm : ∀ X Y, gap X Y = gap Y X
  triangle : ∀ X Y Z, gap X Z ≤ gap X Y + gap Y Z
  cont : ∀ X, Continuous (gap X)
  choi : ∀ X Y, IsSelfAdjoint (X - Y) →
    traceNorm (X - Y) ≤ 2 * Fintype.card D * gap X Y

namespace Criterion
variable (C : Criterion D) (Y : Ω → Mat D)

def candidate (ε : ℝ) (w : Fin k → Ω) (M : Mat D) : Prop :=
  (∃ i, Y (w i) = M) ∧ ∃ S : Finset (Fin k), k < 2 * S.card ∧
    ∀ j ∈ S, C.gap M (Y (w j)) ≤ 2 * ε

def pick (ε : ℝ) (w : Fin k → Ω) : Mat D := by
  classical
  exact if h : ∃ M, C.candidate Y ε w M then h.choose else 0

private theorem overlap (S T : Finset (Fin k)) (hs : k < 2*S.card) (ht : k < 2*T.card) :
    ∃ j ∈ S, j ∈ T := by
  have hu := card_union_add_card_inter S T
  have hb := card_le_univ (S ∪ T)
  rw [Fintype.card_fin] at hb
  have hp : 0 < (S ∩ T).card := by omega
  obtain ⟨j,hj⟩ := card_pos.mp hp
  exact ⟨j,mem_inter.mp hj⟩

omit [Fintype Ω] in
theorem majority {S : Finset Ω} {X : Mat D} (hs : ∀ y ∈ S, C.gap X (Y y) ≤ ε)
    {w : Fin k → Ω} (hw : k < 2 * (votes S w).card) :
    C.gap X (C.pick Y ε w) ≤ 3*ε := by
  have hg (j : Fin k) (hj : j ∈ votes S w) : C.gap X (Y (w j)) ≤ ε := by
    classical
    exact hs _ (mem_filter.mp hj).2
  obtain ⟨j,hj,_⟩ := overlap _ _ hw hw
  have he : ∃ M, C.candidate Y ε w M := by
    refine ⟨Y (w j),⟨j,rfl⟩,votes S w,hw,?_⟩
    intro i hi
    refine (C.triangle _ X _).trans ?_
    rw [C.symm _ X]
    linarith only [hg _ hj,hg _ hi]
  have hc : C.candidate Y ε w (C.pick Y ε w) := by
    unfold pick
    rw [dite_eq_left he]
    exact he.choose_spec
  obtain ⟨T,ht,hv⟩ := hc.2
  obtain ⟨i,hi,hit⟩ := overlap _ _ hw ht
  refine (C.triangle _ (Y (w i)) _).trans ?_
  rw [C.symm _ (C.pick Y ε w)]
  linarith only [hg _ hi,hv _ hit]
end Criterion

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.Criterion.majority
