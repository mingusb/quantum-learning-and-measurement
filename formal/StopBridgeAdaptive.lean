import StopBridgeRunCost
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

inductive Adaptive (D : Type) [Fintype D] [DecidableEq D] (cap : ℕ) (S : ℝ) :
    {Y : Type} → [Fintype Y] → Run D Y → Prop
  | start {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y]
      {F : Flow D B Y} {a : Col B} (hf : Tree D cap true S F) (ha : weight a = 1) :
      Adaptive D cap S (Run.start F a)
  | join {Y : Type} [Fintype Y] {Z : Y → Type} [∀ y, Fintype (Z y)]
      {L : Run D Y} {G : ∀ y, Run D (Z y)} (h : Adaptive D cap S L)
      (hg : ∀ y, Adaptive D cap S (G y)) :
      Adaptive D cap S (L.thenDo G)

namespace Adaptive

variable (h : Adaptive D cap S L)
include h

theorem valid : L.Valid := by
  induction h with
  | start hf ha => exact Run.valid_start hf ha
  | join _ _ ih ig => exact ih.thenDo ig

theorem nonneg : 0 ≤ S := by
  induction h with
  | start hf _ => exact hf.nonneg
  | join _ _ ih _ => exact ih

theorem mono {S' : ℝ} (hs : S ≤ S') : Adaptive D cap S' L := by
  induction h with
  | start hf ha => exact .start (hf.mono hs) ha
  | join _ _ ih ig => exact .join ih ig

theorem trim (hn : ∀ y, L.length y ≤ n) :
    Adaptive D cap (min S (((n-1:ℕ):ℝ) * cap)) L := by
  induction h with
  | start hf ha => exact .start (hf.budget hn) ha
  | join _ hg ih ig =>
    exact .join (ih (Run.length_first (fun y => (hg y).valid) hn))
      (fun y => ig y (Run.length_next hn y))

theorem process (ht : ∀ y, T y ∈ Set.Icc (0:ℝ) 1) :
    Noise.Process L.amplitude L.length L.output T := h.valid.process ht

theorem test (ht : ∀ y, T y ∈ Set.Icc (0:ℝ) 1) :
    PathTest L.amplitude L.length T := (h.process ht).test

#print axioms valid
#print axioms trim
#print axioms process
#print axioms test
end Adaptive
end Cuts
end Phase.Certification.Integrated
