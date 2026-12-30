import StopBridgeKernelSpace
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

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Sequential
variable {a : ℝ}

namespace Instrument
variable {B : Register} {Y : Events} {C : Y.X → Register} {M : Instrument B Y C}
  {G : ∀ x, Reply D (C x).X n} {P : Mat B.X}


def part (M : Instrument B Y C) (P : Mat B.X) (x : Y.X) : Mat (C x).X :=
  pass (M.factors x) P

theorem part_pos (M : Instrument B Y C) (hp : P.PosSemidef) (x : Y.X) :
    (M.part P x).PosSemidef := pass_pos _ hp

def Evaluates (M : Instrument B Y C) (G : ∀ x, Reply D (C x).X n) :=
  ∀ (P : Mat B.X), P.PosSemidef → ∀ J, Channel J →
    Integrable (fun x => G x (M.part P x) (fun _ => J)) Y.mass

theorem Valid.evaluates_keep (h : M.Valid) (hm : M.Recorded G)
    (hf : ∀ x, Y.good x → Reduced cap S fresh s (G x)) : M.Evaluates G :=
  fun _ hp _ hj => Reply.Recorded.integrable hm Y.full h.integrable hf hp (fun _ => hj)

theorem Valid.evaluates_prepare (h : M.Valid) (hm : M.Recorded G)
    (hf : ∀ x, Y.good x → Prepare.Works cap S fresh s (M.factors x) (G x)) : M.Evaluates G :=
  fun _ hp _ hj => Prepare.Works.integrable hm Y.full h.integrable hf hp (fun _ => hj)

theorem Valid.adjacent {U : Bool → ∀ x, Reply D (C x).X n} {V : Bool → ∀ x, Reply D (C x).X m}
    (h : M.Valid) (hu : ∀ b, M.Evaluates (U b)) (hv : ∀ b, M.Evaluates (V b))
    (hp : P.PosSemidef) (hj : Channel J)
    (he : ∀ x, Y.good x → Adjacent (M.part P x).trace.re
      (fun b => U b x (M.part P x) (fun _ => J)) (fun b => V b x (M.part P x) (fun _ => J))) :
    Adjacent P.trace.re (fun b => M.run (U b) P (fun _ => J))
      (fun b => M.run (V b) P (fun _ => J)) :=
  Adjacent.transfer (L := fun x b => U b x (M.part P x) (fun _ => J))
    (R := fun x b => V b x (M.part P x) (fun _ => J))
    h.integrable h.total (fun b => hu b _ hp _ hj) (fun b => hv b _ hp _ hj)
      (Y.full.mono he)

#print axioms Valid.evaluates_keep
#print axioms Valid.evaluates_prepare
#print axioms Valid.adjacent
end Instrument
end Sequential
end Cuts
end Phase.Certification.Integrated
