import ResetBridgeObstructMix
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

variable {f g : Ω → ℝ} {x y : Ω → ℝ}


abbrev Batch (n : Type) (k : ℕ) := Fin k → Mat n

def same (k : ℕ) (X : Mat n) : Batch n k := fun _ => X

structure Packet (V : Submodule ℝ (Mat n)) {k : ℕ}
    (G : Batch n k → Ω → ℝ) (c : Ω → ℕ) : Prop where
  mass : ∀ T, (∀ i, proc V (T i)) → Mass (G T)
  slot : ∀ T j y, ∃ L : Mat n →ₗ[ℝ] ℝ, ∀ Z, G (Function.update T j Z) y = L Z
  count : ∀ y, c y ≤ k
  silent : ∀ T S, (∀ i, proc V (T i)) → (∀ i, proc V (S i)) →
    ∀ y, (∀ i : Fin k, i.val < c y → T i = S i) → G T y = G S y

def play (G : Batch n k → Ω → ℝ) (Q : Ω → Eval n α) : Eval n α :=
  fun X g => Compete.average (G (same k X)) (fun i => Q i X g)

inductive Strategy (V : Submodule ℝ (Mat n)) (R : ℕ) (α : Type) :
    ℕ → Eval n α → Prop
  | endAt {N : ℕ} (a : α) : Strategy V R α N (ret a)
  | stage {Ω : Type} [Fintype Ω] {N k : ℕ}
      {G : Batch n k → Ω → ℝ} {c : Ω → ℕ} {Q : Ω → Eval n α}
      (hk : k ≤ R) (hg : Packet V G c) (hc : ∀ i, c i ≤ N)
      (next : ∀ i, Strategy V R α (N - c i) (Q i)) :
      Strategy V R α N (play G Q)

variable {P : Eval n α} {Q : α → Eval n β}

omit [Nonempty n] [Fintype n] in
theorem Strategy.cap (h : Strategy V R α N P) (hN : N ≤ M) : Strategy V R α M P := by
  induction h generalizing M with
  | endAt a => exact .endAt a
  | stage hk hg hc _ ih =>
    exact .stage hk hg (fun i => (hc i).trans hN)
      (fun i => ih i (Nat.sub_le_sub_right hN _))

omit [Nonempty n] [Fintype n] in
theorem Strategy.append (hp : Strategy V R α N P) (hq : ∀ a, Strategy V R β M (Q a)) :
    Strategy V R β (N + M) (bind P Q) := by
  induction hp with
  | endAt a => exact (hq a).cap (Nat.le_add_left _ _)
  | @stage Ω _ N k G c U hk hg hc _ ih =>
    have he (i) : N - c i + M = N + M - c i := by have := hc i; omega
    exact .stage (Q := fun i => bind (U i) Q) hk hg
      (fun i => (hc i).trans (Nat.le_add_right _ _))
      (fun i => (ih i).cap (he i).le)

omit [Nonempty n] [Fintype n] in
theorem Strategy.unit (hp : Strategy V R α N P) (hx : proc V X) (d : α → ℝ)
    (hd : ∀ y, d y ∈ Set.Icc (0:ℝ) 1) : P X d ∈ Set.Icc (0:ℝ) 1 := by
  induction hp with
  | endAt a => exact hd _
  | stage _ hg _ _ ih => exact (hg.mass _ (fun _ => hx)).average ih

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.Strategy.append
#print axioms QuantumLearning.Reset.Reuse.Compete.Strategy.unit
