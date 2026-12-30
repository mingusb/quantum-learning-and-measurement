import StopBridgeBranchWeights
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
variable {L : I → Type} [∀ i, Fintype (L i)]
  {Y' : I → Type} [∀ i, Fintype (Y' i)]
  {R' : ∀ i, Matrix (L i) B ℂ}

structure Flow (D B Y : Type) where
  run : Mat D → Col B → Y → ℂ
  output : Mat (D × D) → Mat B → Y → ℝ
  length : Y → ℕ

namespace Flow

def read (D : Type) (M : Matrix Y B ℂ) : Flow D B Y where
  run _ a y := (M*a) y ()
  output _ P y := (push M P y y).re
  length _ := 0

def branch (R : ∀ i, Matrix (L i) B ℂ) (G : ∀ i, Flow D (L i) (Y' i)) :
    Flow D B (Σ i, Y' i) where
  run V a y := (G y.1).run V (R y.1*a) y.2
  output J P y := (G y.1).output J (push (R y.1) P) y.2
  length y := (G y.1).length y.2

def next (W : Matrix (D × E) B ℂ) (H : Flow D (D × E) Y) : Flow D B Y where
  run V a := H.run V (extended E V * (W*a))
  output J P := H.output J (send J (push W P))
  length y := H.length y + 1

def cost (H : Flow D B Y) (a : Col B) := calls (H.run 1 a) H.length

def energy (H : Flow D B Y) (q : X → ℝ) (v : X → Col D) (z : ℂ)
    (a : Col B) (b : X → Col B) :=
  ∑ x, q x * ∑ y, ‖H.run 1 a y - H.run (turn (v x) z) (b x) y‖^2

omit [Fintype B] [DecidableEq B] [Fintype D] in
theorem cost_nonneg (H : Flow D B Y) (a : Col B) : 0 ≤ H.cost a :=
  calls_nonneg _ _

omit [DecidableEq B] [Fintype D] in
theorem cost_read (D : Type) [DecidableEq D] (M : Matrix Y B ℂ) (a : Col B) :
    (read D M).cost a = 0 := by
  simp [cost,calls,read]

omit [Fintype D] in
theorem energy_read {M : Matrix Y B ℂ} (hm : Mᴴ * M = 1)
    (q : X → ℝ) (v : X → Col D) (z : ℂ) (a : Col B) (b : X → Col B) :
    (read D M).energy q v z a b = potential q a b := by
  rw [← terminal_potential hm]
  simp only [energy,read,potential,weight_sum,Matrix.sub_apply]

#print axioms cost_nonneg
#print axioms cost_read
#print axioms energy_read
end Flow
end Cuts
end Phase.Certification.Integrated
