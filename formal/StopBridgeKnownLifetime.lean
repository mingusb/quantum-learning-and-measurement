import StopBridgeKnownRisk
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


def Law (T : Mat D) (perfect : Bool) (A : Mat (D × D) → Prop) (l : Limit)
    (k : ℕ) (S ε η : ℝ) :=
  let v := Resources.cost (dim D) S ε * log (1/η)
  costBand v (fixed T perfect A l η) ∧ costBand v (costs T perfect A l η) ∧
    ∀ n, 0 < n → Build.band (Build.scale D n k S ε) (misses T A l n)

theorem Pair.law (h₀ : Pair T A B) :
    Law T perfect A l k S ε η ↔ Experiment.Path.Law perfect B l k S ε η := by
  simp only [Law,Experiment.Path.Law,h₀.fixed_eq,h₀.costs_eq,h₀.miss_eq]

theorem channels (ht : Tᴴ * T = 1) (hv : l.Valid) (hd : 2 ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : allowed perfect η) :
    Law T perfect (noise T ε) l (l.size D) (l.room D) ε η :=
  (noise_pair ht ε).law.mpr (Experiment.Path.channels hv hd he he' hr)

theorem unitaries (ht : Tᴴ * T = 1) (hv : l.Valid) (ho : ordinary D ε)
    (hr : allowed perfect η) :
    Law T perfect (gates T ε) l (l.size D) (l.room D) ε η :=
  (gates_pair ht ε).law.mpr (Experiment.Path.gates hv ho hr)

theorem special (ht : Tᴴ * T = 1) (hv : l.Valid) (hd : Fintype.card D = 2)
    (he : 1/2 < ε) (he' : ε ≤ 1) (hr : allowed perfect η) :
    Product.cost_order (Arc.cost ε η) 363 1 (fixed T perfect (gates T ε) l η) ∧
    Product.cost_order (Arc.cost ε η) 363 1 (costs T perfect (gates T ε) l η) := by
  rw [(gates_pair ht ε).fixed_eq,(gates_pair ht ε).costs_eq]
  exact Experiment.Path.qubit hv hd he he' hr

#print axioms channels
#print axioms unitaries
#print axioms special
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
