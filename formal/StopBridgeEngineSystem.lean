import StopBridgeEngineGates
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}



namespace Engine
variable {fresh : Bool} {s : ℝ} {F' : Flow D (D × E) Y}
  {Y' : I → Type} [∀ i, Fintype (Y' i)] {P' : ∀ i, Flow D (L' i) (Y' i)}
  {M' : Matrix Y B ℂ} {u₀ : Col B} {G₀ : ∀ y, Run D (Z y)}

variable {v₀ : Y → Value D} {v₁ v₂ : Value D} {P₁ P₂ : Response D B}


structure System (D : Type) [Fintype D] [DecidableEq D] (cap : ℕ) (S : ℝ) where
  complete : ℕ → Value D → Prop
  openBlock : ∀ {B : Type} [Fintype B] [DecidableEq B],
    Bool → ℝ → ℕ → Response D B → Prop
  close {n : ℕ} {p : ℝ} : 0 ≤ S → p ∈ Set.Icc (0:ℝ) 1 → complete n (Engine.close D p)
  same {n : ℕ} {v u : Value D} : complete n v → (∀ J, Channel J → ∀ b, v J b = u J b) →
    complete n u
  congr {B : Type} [Fintype B] [DecidableEq B] {f : Bool} {s : ℝ} {n : ℕ}
    {v u : Response D B} : openBlock f s n v →
    (∀ P J, Channel J → ∀ b, v P J b = u P J b) → openBlock f s n u
  beginBlock {B : Type} [Fintype B] [DecidableEq B] {n : ℕ}
    {v : Response D B} {a : Col B} : 0 ≤ S → weight a = 1 →
    openBlock true S n v → complete n (v (project a))
  vacant {B : Type} [Fintype B] [DecidableEq B] {f : Bool} {s : ℝ} {n : ℕ} :
    0 ≤ s → IsEmpty B → openBlock f s n (0 : Response D B)
  read {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y] {f : Bool} {s : ℝ}
    {n : ℕ} {M : Matrix Y B ℂ} {v : Y → Value D} : 0 ≤ s → Mᴴ * M = 1 →
    (∀ y, complete n (v y)) → openBlock f s n (Engine.read M v)
  branch {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] {L : I → Type}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {f : Bool} {s : ℝ}
    {n : ℕ} {V : ∀ i, Matrix (L i) B ℂ} {v : ∀ i, Response D (L i)} : 0 ≤ s → Complete V →
    (∀ i, openBlock f s n (v i)) → openBlock f s n (Engine.branch V v)
  call {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {f : Bool} {s : ℝ} {n : ℕ} {W : Matrix (D × E) B ℂ} {v : Response D (D × E)} :
    Nonempty B → Nonempty (D × E) → (f = true ∨ 2 ≤ Fintype.card B) →
    edge B D f ≤ cap → 0 ≤ s - edge B D f → Wᴴ * W = 1 →
    openBlock false (s - edge B D f) n v → openBlock f s (n+1) (Engine.query W v)

namespace System
variable (A₀ : System D cap S)

theorem tree (ht : Tree D cap fresh s F) (hn : ∀ y, F.length y ≤ n)
    (hv : ∀ y, A₀.complete (n - F.length y) (v₀ y)) :
    A₀.openBlock fresh s n (follow F v₀) := by
  induction ht generalizing n with
  | read hs hm =>
    rw [follow_read]
    exact A₀.read hs hm hv
  | @branch B I _ _ _ L Y _ _ _ V G _ _ hs hV _ ih =>
    rw [follow_branch]
    exact A₀.branch hs hV fun i => ih i (fun y => hn ⟨i,y⟩) (fun y => hv ⟨i,y⟩)
  | @call B E Y _ _ _ _ _ W G f s hy hc hk hw hg ih =>
    rcases isEmpty_or_nonempty B with hb|hb
    · have h := Tree.call hy hc hk hw hg
      rw [follow_empty hb h]
      exact A₀.vacant h.nonneg hb
    cases n with
    | zero =>
      obtain ⟨y⟩ := hy
      exact False.elim (Nat.not_succ_le_zero _ (hn y))
    | succ n =>
      have hh := ih (n:=n) (v₀:=v₀) (fun y => Nat.le_of_succ_le_succ (hn y))
        (fun y => by rw [← Nat.succ_sub_succ_eq_sub];exact hv y)
      exact A₀.congr (A₀.call hb (nonempty hb hw) hc hk hg.nonneg hw hh)
        (fun P _ hj b => (follow_query W hw hg.valid v₀ P hj b).symm)

#print axioms tree
end System
end Engine
end Cuts
end Phase.Certification.Integrated
