import StopBridgeCountedControl
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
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

open QuantumLearning.Reset.Reuse

namespace Sequential
namespace Instruments

variable {I : Type} {B : Register} {C : I → Register}


structure Readout (B : Register) {I : Type} (C : I → Register) where
  sectors : Type
  count : Countable sectors
  label : sectors → I
  outcome : sectors → Type
  space : ∀ i, MeasurableSpace (outcome i)
  maps : ∀ i, Sector (outcome i) B.X (C (label i)).X
  normalized : Sector.Counted.Normalized maps
  good : ∀ i, outcome i → Prop
  full : ∀ i, ∀ᵐ x ∂(maps i).mass, good i x

attribute [instance] Readout.count Readout.space

namespace Readout
variable (M : Readout B C)

abbrev Event := Σ i, M.outcome i

def tag (x : M.Event) := M.label x.1

def output (x : M.Event) := C (M.tag x)

def events : Events where
  X := M.Event
  measurable := inferInstance
  mass := Sector.Counted.reference M.maps
  finite := M.normalized.finite
  good x := M.good x.1 x.2
  full := Sector.Counted.full (p:=fun x => M.good x.1 x.2) M.full

def operation : Instrument B M.events M.output where
  rank y := (M.output y).X × B.X
  finite _ := inferInstance
  factors := Sector.Counted.maps M.maps

theorem valid : M.operation.Valid :=
  ⟨M.normalized.integrable,M.normalized.total⟩

def transfer (P : Mat B.X) (x : M.Event) : Mat (M.output x).X :=
  Records.forward P ((M.maps x.1).density x.2)

theorem transfer_eq (P : Mat B.X) (x : M.Event) :
    M.operation.part P x = M.transfer P x :=
  (M.maps x.1).pass_eq x.2 P

theorem transfer_pos {P : Mat B.X} (hp : P.PosSemidef) (x : M.Event) :
    (M.transfer P x).PosSemidef :=
  M.transfer_eq P x ▸ M.operation.part_pos hp x

theorem recover (P : Mat B.X) (i : M.sectors) {t : Set (M.outcome i)} (ht : MeasurableSet t) :
    (∫ x in t, M.transfer P ⟨i,x⟩ ∂(M.maps i).mass) =
      Records.forward P ((M.maps i).op t) := by
  simp_rw [← M.transfer_eq]
  exact (M.maps i).output_event ht P

#print axioms valid
#print axioms recover
end Readout
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
