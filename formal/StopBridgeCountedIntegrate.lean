import StopBridgeCountedDevice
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

namespace Readout
variable (M : Readout B C) {P : Mat B.X}


abbrev Values := ∀ x : M.Event, Mat (M.output x).X → ℝ × ℝ

def value (Q : M.Values) (P : Mat B.X) :=
  ∑' i, ∫ x, Q ⟨i,x⟩ (M.transfer P ⟨i,x⟩) ∂(M.maps i).mass

omit [Fintype D] [DecidableEq D] in
theorem compare (Q : M.Values) (G : ∀ x, Reply D (M.output x).X n)
    (h : Integrable (fun x => G x (M.operation.part P x) K) M.events.mass)
    (he : ∀ x, M.events.good x → Q x (M.transfer P x) = G x (M.transfer P x) K) :
    HasSum (fun i => ∫ x, Q ⟨i,x⟩ (M.transfer P ⟨i,x⟩) ∂(M.maps i).mass)
      (M.operation.run G P K) := by
  refine (Sector.Counted.total h).congr_fun fun i =>
    integral_congr_ae ((M.full i).mono fun x hx => ?_)
  change _ = G ⟨i,x⟩ (M.operation.part P ⟨i,x⟩) K
  rw [M.transfer_eq]
  exact he _ hx

omit [Fintype D] [DecidableEq D] in
theorem matched (Q : M.Values) (G : ∀ x, Reply D (M.output x).X n)
    (h : Integrable (fun x => G x (M.operation.part P x) K) M.events.mass)
    (he : ∀ x, M.events.good x → Q x (M.transfer P x) = G x (M.transfer P x) K) :
    M.value Q P = M.operation.run G P K :=
  (M.compare Q G h he).tsum_eq

theorem observed {G : ∀ x, Reply D (M.output x).X n}
    (hm : ∀ i, ∀ K, (∀ j, Channel (K j)) →
      Measurable (fun p : M.outcome i × Mat (C (M.label i)).X => G ⟨i,p.1⟩ p.2 K)) :
    M.operation.Recorded G :=
  Sector.Counted.merged (D:=D) (n:=n) (B:=B.X) (C₀:=fun i => (C (M.label i)).X)
    (A₀:=M.maps) (Q₀:=fun i x => G ⟨i,x⟩) fun i =>
    Sector.measurable_reply (fun x => G ⟨i,x⟩) (M.maps i) (hm i)

#print axioms compare
#print axioms matched
#print axioms observed
end Readout
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
