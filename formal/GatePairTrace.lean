import GatePairGram

/-!
# Rounding a hybrid bound into a feasible Gram path

Calls and endings have indices in Fin L, starting at zero. A live
pair is indexed by the number of calls already made. The pair at the
last boundary is zero, so no probability can escape the list.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {L : ℕ} {γ : Fin L → Angle} {allowed : Fin L → Prop}

/-- The exact stopping and continuation recursion on one fresh block. -/
structure Plan (γ : Fin L → Angle) (allowed : Fin L → Prop) where
  live : Fin (L+1) → Gram
  stop : Fin L → Gram
  first : live 0 = Gram.fresh
  last : live (Fin.last L) = 0
  split : ∀ j, ((live j.castSucc).step (γ j)).Split (stop j) (live j.succ)
  forbidden : ∀ j, ¬ allowed j → stop j = 0

/-- Conditions on the comparisons arising from a general test.
The incoming overlap may be smaller after the previous rounding. -/
structure Bounds (γ : Fin L → Angle) (allowed : Fin L → Prop)
    (X : Fin (L+1) → Gram) (Y : Fin L → Gram) : Prop where
  first : X 0 = Gram.fresh
  last : X (Fin.last L) = 0
  left : ∀ j : Fin L, (X j.castSucc).a = (Y j).a + (X j.succ).a
  right : ∀ j : Fin L, (X j.castSucc).b = (Y j).b + (X j.succ).b
  cross : ∀ j : Fin L, (X j.castSucc).cut (γ j) ≤ (Y j).c + (X j.succ).c
  forbidden : ∀ j, ¬ allowed j → Y j = 0

namespace Bounds

variable {X : Fin (L+1) → Gram} {Y : Fin L → Gram}

theorem advance (h : Bounds γ allowed X Y) (j : Fin L) {G : Gram}
    (hg : G.Covers (X j.castSucc)) :
    ∃ P Q, (G.step (γ j)).Split P Q ∧ P.Covers (Y j) ∧ Q.Covers (X j.succ) :=
  Gram.split_of_le (hg.left.trans (h.left j)) (hg.right.trans (h.right j))
    ((hg.step (γ j)).cross.trans (h.cross j))

theorem round (h : Bounds γ allowed X Y) :
    ∃ p : Plan γ allowed, (∀ j, (p.live j).Covers (X j)) ∧
      (∀ j, (p.stop j).Covers (Y j)) := by
  classical
  have partialPath (k : Fin (L+1)) :
      ∃ (R : Fin (L+1) → Gram) (P : Fin L → Gram), R 0 = Gram.fresh ∧
        (∀ i ≤ k, (R i).Covers (X i)) ∧
        ∀ j : Fin L, j.val < k.val →
          ((R j.castSucc).step (γ j)).Split (P j) (R j.succ) ∧ (P j).Covers (Y j) := by
    induction k using Fin.induction with
    | zero =>
      refine ⟨X,fun _ => 0,h.first,fun i _ => Gram.Covers.refl _,?_⟩
      intro j hj
      exact absurd hj (Nat.not_lt_zero _)
    | succ j ih =>
      obtain ⟨R,P,hr,hx,hy⟩ := ih
      obtain ⟨B,C,hs,hb,hc⟩ := h.advance j (hx j.castSucc le_rfl)
      refine ⟨Function.update R j.succ C,Function.update P j B,?_,?_,?_⟩
      · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm,hr]
      · intro i hi
        by_cases he : i = j.succ
        · rw [he,Function.update_self]; exact hc
        · rw [Function.update_of_ne he]
          exact hx i (Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hi he))
      · intro i hi
        have hij : i ≤ j := Nat.le_of_lt_succ hi
        rw [Function.update_of_ne (Fin.castSucc_lt_succ_iff.mpr hij).ne]
        by_cases he : i = j
        · rw [he,Function.update_self,Function.update_self]; exact ⟨hs,hb⟩
        · rw [Function.update_of_ne he,Function.update_of_ne (mt Fin.succ_inj.mp he)]
          exact hy i (show i < j from lt_of_le_of_ne hij he)
  obtain ⟨R,P,hr,hx,hy⟩ := partialPath (Fin.last L)
  have hv (i) := hx i (Fin.le_last i)
  have hw (j : Fin L) := hy j j.isLt
  have hz (j : Fin L) (hj : ¬ allowed j) : P j = 0 :=
    Gram.Covers.zero (h.forbidden j hj ▸ (hw j).2)
  have hl : R (Fin.last L) = 0 := Gram.Covers.zero (h.last ▸ hv (Fin.last L))
  exact ⟨⟨R,P,hr,hl,fun j => (hw j).1,hz⟩,hv,fun j => (hw j).2⟩

end Bounds

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Bounds.advance
#print axioms QuantumLearning.GatePair.Bounds.round
