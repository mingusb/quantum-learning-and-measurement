import StopBridgeKnownExpected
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

open Phase.Certification.Finite
variable {T₁ V₁ : Mat D} {T₂ : Mat B} {K₁ : Fin n → Mat (D × D)}

namespace Known
variable {T V W : Mat D} {A B : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}

open Build
variable {w₀ : Option ℕ}

variable {M : Set ℝ}

variable {U : Test T H} {R₀ : ℝ≥0∞}


theorem channel_lower (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) (hc : U.Charged S) (hr : reliable p η)
    (h : U.Correct (noise T ε) p η) :
    ENNReal.ofReal (Resources.cost (dim D) S ε * log (1/η)) ≤
      ENNReal.ofReal (6 * Resources.constant) * U.expected :=
  (noise_pair ht ε).expected hc (Standard.channels hd he he') physical_channels hr h

theorem unitary_lower (ht : Tᴴ * T = 1) (ho : ordinary D ε)
    (hc : U.Charged S) (hr : reliable p η) (h : U.Correct (gates T ε) p η) :
    ENNReal.ofReal (Resources.cost (dim D) S ε * log (1/η)) ≤
      ENNReal.ofReal (6 * Resources.constant) * U.expected :=
  (gates_pair ht ε).expected hc (Standard.gates ho) physical_gates hr h

theorem special_lower (ht : Tᴴ * T = 1) (hd : Fintype.card D = 2) (he : 1/2 < ε)
    (he' : ε ≤ 1) (hc : U.Charged S) (hr : Arc.errors p η)
    (h : U.Correct (gates T ε) p η) :
    ENNReal.ofReal (Arc.cost ε η) ≤ ENNReal.ofReal 363 * U.expected := by
  let u₀ := (gates_pair ht ε).backward
  rw [← u₀.expected U]
  have h₀ := u₀.charged hc
  exact charge_of_finite h₀ (by norm_num) fun _ hlim =>
    h₀.capped.exceptional hd he he' hr (u₀.correct h) hlim

#print axioms channel_lower
#print axioms unitary_lower
#print axioms special_lower
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
