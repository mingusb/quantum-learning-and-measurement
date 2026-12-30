import StopBridgeRouteLaw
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




namespace Sequential
variable {f : ℕ → Ledger} {H : Type} {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Loop
variable {M : Loop D H} {root h : H} {x : (M.choice h).X}
  {y : (M.record h x).X} {P : M.State h} {cuts : List ℕ} {b k L : ℕ} {Q : ℝ}

variable {l : Limit} {U : Experiment D H}


def uncharged (D : Type) [Fintype D] (b L : ℕ) : Limit :=
  ⟨b,L,false,((L-1:ℕ):ℝ)*Build.capacity D b⟩

omit [DecidableEq D] in
theorem no_extra_charge (hf : cuts = [] ∨ ∃ rest, cuts = 1 :: rest)
    (ht : cuts.length ≤ L) (hw : ∀ j ∈ cuts, j ≤ b) :
    (uncharged D b L).Fits D cuts := by
  let l : Limit := ⟨b,L,false,spend (level D) cuts⟩
  have h : l.Fits D cuts := ⟨ht,hw,le_rfl⟩
  exact ⟨ht,hw,h.duration hf⟩

theorem uncharged_iff :
    U.Respects (uncharged D b L) ↔ ∀ h, U.loop.Live U.root h → U.loop.fresh h = true →
      ∀ cuts, U.loop.Stretch h cuts → cuts.length ≤ L ∧ ∀ j ∈ cuts, j ≤ b := by
  constructor
  · exact fun h j hj hf p hp => ⟨(h j hj hf p hp).1,(h j hj hf p hp).2.1⟩
  intro h j hj hf p hp
  exact no_extra_charge (hp.fresh_first hf) (h j hj hf p hp).1 (h j hj hf p hp).2

theorem Experiment.channels (hv : l.Valid) (hd : 2 ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) {perfect : Bool} (hr : Build.allowed perfect η) :
    Experiment.Law perfect (ChannelFault D ε) l (l.size D) (l.room D) ε η :=
  Experiment.lifetime hv (Standard.channels hd he he') (fun _ h => h) hr

theorem Experiment.gates (hv : l.Valid) (ho : ordinary D ε)
    {perfect : Bool} (hr : Build.allowed perfect η) :
    Experiment.Law perfect (UnitFault D ε) l (l.size D) (l.room D) ε η :=
  Experiment.lifetime hv (Standard.gates ho) Build.unit_fault hr

#print axioms no_extra_charge
#print axioms uncharged_iff
#print axioms Experiment.channels
#print axioms Experiment.gates
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
