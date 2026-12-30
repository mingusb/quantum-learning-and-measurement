import StopBridgeObservationSeries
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



open QuantumLearning.Reset.Reuse

namespace Observations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {r₀ : ℕ} {M : Mat (Slots n D)} {E : Ω → Mat (Slots n D)}
  {V U : Mat D} {J : Mat (Slots n D)}

variable {Z : Type} {F : Z → Mat (Slots n D)}

variable {T : Type} {L : T → D → ℕ}

def Bounded (L : T → D → ℕ) (r : ℕ) := ∀ (s : Finset T) j, (∑ x ∈ s, L x j) ≤ r

omit [Fintype D] [DecidableEq D] in
theorem bounded (h : ∀ j, HasSum (fun x => L x j) r₀) : Bounded L r₀ := by
  intro s j
  exact ((h j).summable.sum_le_tsum s (fun _ _ => Nat.zero_le _)).trans_eq (h j).tsum_eq

omit [Fintype D] [DecidableEq D] in
theorem sum_rows (h : Bounded L r₀) (B : (D → ℕ) → ℝ≥0∞) (a : ℝ≥0∞)
    (hh : ∀ (X : Type) [Fintype X] (A : X → D → ℕ), Balanced A r₀ →
      ∑ x, B (A x) ≤ a) :
    ∑' x, B (L x) ≤ a := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let A : Option s → D → ℕ
    | none => fun j => r₀ - ∑ x ∈ s, L x j
    | some x => L x.val
  have ha : Balanced A r₀ := by
    intro j
    rw [Fintype.sum_option]
    change (r₀ - ∑ x ∈ s, L x j) + (∑ x : s, L x.val j) = _
    rw [← Finset.sum_subtype s (fun x => Iff.rfl) (fun x => L x j)]
    exact Nat.sub_add_cancel (h s j)
  have he := hh _ A ha
  rw [Fintype.sum_option] at he
  rw [Finset.sum_subtype s (p:=fun x => x ∈ s) (fun _ => Iff.rfl)]
  exact (le_add_self).trans he

#print axioms bounded
#print axioms sum_rows
end Observations
end Phase.Certification.Integrated
