import StopBridgeReply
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


inductive Finitary (D : Type) [Fintype D] [DecidableEq D] (cap : ℕ) (S : ℝ) :
    {B : Type} → [Fintype B] → [DecidableEq B] → Bool → ℝ → {n : ℕ} → Reply D B n → Prop
  | finish {B : Type} [Fintype B] [DecidableEq B] {fresh : Bool} {s p : ℝ} {n : ℕ}
      (hs : 0 ≤ s) (hp : p ∈ Set.Icc (0:ℝ) 1) :
      Finitary D cap S fresh s (Reply.finish (B := B) (n := n) p)
  | reset {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
      {fresh : Bool} {s : ℝ} {n : ℕ} {a : Col C} {G : Reply D C n}
      (hs : 0 ≤ s) (ha : weight a = 1) (hg : Finitary D cap S true S G) :
      Finitary D cap S fresh s (Reply.reset (B := B) a G)
  | split {B I : Type} [Fintype B] [DecidableEq B] [Fintype I]
      {L : I → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
      {fresh : Bool} {s : ℝ} {n : ℕ} {V : ∀ i, Matrix (L i) B ℂ} {G : ∀ i, Reply D (L i) n}
      (hs : 0 ≤ s) (hv : Complete V) (hg : ∀ i, Finitary D cap S fresh s (G i)) :
      Finitary D cap S fresh s (Reply.split V G)
  | call {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
      {fresh : Bool} {s : ℝ} {n : ℕ} {W : Matrix (D × E) B ℂ} {G : Reply D (D × E) n}
      (hn : Nonempty (D × E)) (hc : fresh = true ∨ 2 ≤ Fintype.card B)
      (hk : edge B D fresh ≤ cap) (hw : Wᴴ * W = 1)
      (hg : Finitary D cap S false (s - edge B D fresh) G) :
      Finitary D cap S fresh s (Reply.next W G)

theorem Finitary.form (h : Finitary D cap S fresh s R₁) : Form R₁ := by
  induction h with
  | finish => exact Reply.form_finish _
  | reset _ _ _ ih => exact Reply.form_reset _ ih
  | split _ _ _ ih => exact Reply.form_split _ ih
  | call _ _ _ _ _ ih => exact Reply.form_next _ ih

#print axioms Finitary.form
end Cuts
end Phase.Certification.Integrated
