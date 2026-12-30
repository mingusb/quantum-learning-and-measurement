import ResetBridgeObstructPower
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}


def cut (k i : ℕ) (X Y : Mat n) : Batch n k :=
  fun j => if j.val < i then X else Y

omit [Nonempty n] [Fintype n] [DecidableEq n] in
lemma cut_zero (k : ℕ) (X Y : Mat n) : cut k 0 X Y = same k Y := by
  funext i
  simp [cut,same]

omit [Nonempty n] [Fintype n] [DecidableEq n] in
lemma cut_last (k : ℕ) (X Y : Mat n) : cut k k X Y = same k X := by
  funext i
  simp only [cut, i.isLt,↓reduceIte,same]

omit [Nonempty n] [Fintype n] in
lemma cut_proc (k i : ℕ) (hx : proc V X) (hy : proc V Y) (j : Fin k) :
    proc V (cut k i X Y j) := by
  unfold cut
  split <;> assumption

omit [Nonempty n] [Fintype n] [DecidableEq n] in
lemma cut_step (i : Fin k) (X Y : Mat n) :
    Function.update (cut k i.val X Y) i X = cut k (i.val+1) X Y := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [cut]
  rw [Function.update_of_ne hj]
  simp only [cut,show (j.val < i.val + 1) = (j.val < i.val) from propext (by omega)]

omit [Nonempty n] [Fintype n] [DecidableEq n] in
lemma cut_same (i : Fin k) (X Y : Mat n) :
    Function.update (cut k i.val X Y) i Y = cut k i.val X Y := by
  have he : cut k i.val X Y i = Y := by simp [cut]
  simpa only [he] using Function.update_eq_self i (cut k i.val X Y)

omit [Nonempty n] [Fintype n] in
lemma Packet.cut_end (hg : Packet V G c) (hx : proc V X) (hy : proc V Y)
    (y : Ω) {i : ℕ} (hi : c y ≤ i) :
    G (cut k i X Y) y = G (same k X) y := by
  apply hg.silent _ _ (cut_proc _ _ hx hy) (fun _ => hx)
  intro j hj
  simp only [cut,hj.trans_le hi,↓reduceIte]

omit [Nonempty n] [Fintype n] in
lemma Packet.updated (hg : Packet V G c) (hx : proc V X) (hy : proc V Y)
    (hz : proc V Z) (i : Fin k) :
    Mass (G (Function.update (cut k i.val X Y) i Z)) := by
  apply hg.mass
  intro j
  by_cases he : j = i
  · subst j
    rwa [Function.update_self]
  rw [Function.update_of_ne he]
  exact cut_proc _ _ hx hy _

omit [Nonempty n] [Fintype n] in
lemma Packet.inactive (hg : Packet V G c) (hx : proc V X) (hy : proc V Y)
    (hz : proc V Z) (i : Fin k) (y : Ω) (hi : c y ≤ i.val) :
    G (Function.update (cut k i.val X Y) i Z) y = G (same k X) y := by
  refine hg.silent _ _ ?_ (fun _ => hx) _ ?_
  · intro j
    by_cases he : j = i
    · subst j
      rwa [Function.update_self]
    rw [Function.update_of_ne he]
    exact cut_proc _ _ hx hy _
  intro j hj
  rw [Function.update_of_ne (by omega : j ≠ i)]
  simp only [cut,hj.trans_le hi,↓reduceIte]

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.Packet.cut_end
#print axioms QuantumLearning.Reset.Reuse.Compete.Packet.inactive
