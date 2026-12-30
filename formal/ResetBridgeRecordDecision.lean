import ResetBridgeRecordSparse
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open Precision Fit

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Z : Mat n}
variable {L : Set (List ℕ)} {l : List ℕ} {Q : Ω → Mat n → ℝ}
variable {N R m k : ℕ} {ε ξ w : ℝ}
open Compete

variable {G : Batch n k → Y → ℝ} {c : Y → ℕ} {H : Mat n → ℝ}

inductive Decision (V : Submodule ℝ (Mat n)) (R : ℕ) : ℕ → (Mat n → ℝ) → Prop
  | finish {N : ℕ} (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) : Decision V R N (fun _ => q)
  | finite {ι : Type} [Fintype ι] {N k : ℕ} {G : Batch n k → ι → ℝ}
      {c : ι → ℕ} {Q : ι → Mat n → ℝ}
      (hk : k ≤ R) (hg : Packet V G c) (hc : ∀ i, c i ≤ N)
      (next : ∀ i, Decision V R (N - c i) (Q i)) :
      Decision V R N (fun X => ∑ i, G (same k X) i * Q i X)
  | stage {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
      {N k : ℕ} {G : Batch n k → Y → ℝ} {c : Y → ℕ} {Q : Y → Mat n → ℝ}
      (hk : k ≤ R) (hg : Kernel V μ G c) (hc : ∀ y, c y ≤ N)
      (hi : ∀ X, proc V X → Integrable (fun y => G (same k X) y * Q y X) μ)
      (next : ∀ i, Decision V R (N - c i) (Q i)) :
      Decision V R N (fun X => ∫ y, G (same k X) y * Q y X ∂μ)

omit [Nonempty n] [Fintype n] in
theorem finite_decision {β : Type} {p : Eval n β} (hp : Strategy V R β N p) {d : β → ℝ}
    (hd : ∀ a, d a ∈ Set.Icc (0:ℝ) 1) :
    Decision V R N (fun X => p X d) := by
  induction hp with
  | endAt a => exact .finish _ (hd a)
  | @stage ι _ N k G c Q hk hg hc _ ih =>
    exact .finite (Q := fun i X => Q i X d) hk hg hc ih

abbrev Chance := Set.Icc (0:ℝ) 1

omit [Nonempty n] in
theorem Decision.reduce (h : Decision V R N H) (x : J → Mat n) (hx : ∀ j, proc V (x j)) :
    ∃ p : Eval n Chance, Strategy V R Chance N p ∧ ∀ j, p (x j) Subtype.val = H (x j) := by
  induction h with
  | finish q hq => exact ⟨_,.endAt ⟨q,hq⟩,fun _ => rfl⟩
  | @finite ι _ N k G c Q hk hg hc _ ih =>
    choose p hp he using ih
    refine ⟨_,.stage hk hg hc hp,fun j => ?_⟩
    simp only [play,Compete.average,he]
  | @stage Y _ μ _ N k G c Q hk hg hc hi _ ih =>
    let q := fun y j => G (same k (x j)) y * Q y (x j)
    obtain ⟨m,f,w,hw,he⟩ := hg.sparse (q := q) (fun j => hi _ (hx j))
    choose p hp ht using fun i => ih (f i)
    refine ⟨_,.stage hk hw (fun i => hc _) hp,fun j => ?_⟩
    refine Eq.trans ?_ (he j)
    simp only [play,Compete.average,restrictLaw,ht,q,mul_assoc]

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.finite_decision
#print axioms QuantumLearning.Reset.Reuse.Records.Decision.reduce
