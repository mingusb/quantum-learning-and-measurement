import StopBridgeSliceWeak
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

open Loop
namespace Slice

variable {H : Type} {M : Loop D H} {h : H} {x : (M.choice h).X}
  {P : M.State h} {Q : Mat (M.Output h x)} {b : Bool}
  {T : Mat D} {A : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}
  {U : Known.Test T H} {R : Board.Trial T} {w₀ : Option ℕ}

open Engine Engine.Machine Transfer

variable {G : Graph D} {k : ℕ} {W : Wiring G k S}

theorem decode_finite (W : Wiring G k S) (h : G.H) (i : (G.gate h).X) :
    Finite (W.decode h i).Event := by
  by_cases hg : (G.gate h).go i = true
  · rw [W.on_call hg]
    exact inferInstanceAs (Finite (Σ _ : (G.gate h).Y i, Unit))
  rw [Wiring.decode,dite_eq_right hg]
  exact inferInstanceAs (Finite (Σ _ : (Transfer.joint G ⟨h,i⟩).X, Unit))

theorem wired (W : Wiring G k S) : Branching W.board.loop :=
  ⟨fun a => inferInstanceAs (Finite (Σ _ : (G.gate a.1).X, Unit)),
    fun a u => decode_finite W a.1 u.1⟩

theorem wired_tree (Z : Source D k n S) (ht : Tᴴ * T = 1) : FiniteTree (Z.test ht) :=
  ⟨wired Z.circuit,reachable (wired Z.circuit) (Z.by_limit ht)⟩

theorem aimed_tree (Z : Source D k n S) (ht : Tᴴ * T = 1) : FiniteTree (Z.aimed ht) :=
  wired_tree (Z.rotated (Known.adjoint ht)) ht

#print axioms wired
#print axioms wired_tree
#print axioms aimed_tree
end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
