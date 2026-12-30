import ResetBridgeRecordContraction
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
open scoped ENNReal

variable {T : Type} [MeasurableSpace T] {p : Mat n → Measure T} {d : T → Model V}

def compound (g : ι → ℝ) (ν : ι → Measure T) :=
  Measure.sum fun i => ENNReal.ofReal (g i) • ν i

lemma compound_prob {g : ι → ℝ} (hg : Mass g) {ν : ι → Measure T}
    (hν : ∀ i, IsProbabilityMeasure (ν i)) : IsProbabilityMeasure (compound g ν) := by
  rw [isProbabilityMeasure_iff,compound, Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [_root_.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hg.1 i),hg.2,ENNReal.ofReal_one]

lemma compound_value {g : ι → ℝ} (hg : Mass g) {ν : ι → Measure T}
    (hν : ∀ i, IsProbabilityMeasure (ν i)) {s : Set T} (hs : MeasurableSet s) :
    (compound g ν).real s = ∑ i, g i * (ν i).real s := by
  have hf (i) : ENNReal.ofReal (g i) * (ν i) s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [measureReal_def,compound,Measure.sum_apply _ hs,tsum_fintype]
  simp only [_root_.smul_apply,smul_eq_mul, ENNReal.toReal_sum (fun i _ => hf i),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (hg.1 _),measureReal_def]

def event (s : Set T) (x : T) : ℝ := s.indicator (fun _ => 1) x

omit [MeasurableSpace T] in
lemma event_unit (s : Set T) (x : T) : event s x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ s <;> simp [event,hx]

lemma event_dirac (x : T) {s : Set T} (hs : MeasurableSet s) :
    (Measure.dirac x).real s = event s x := by
  rw [measureReal_def,Measure.dirac_apply' _ hs]
  by_cases hx : x ∈ s <;> simp [event,hx]

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.compound_prob
#print axioms QuantumLearning.Reset.Reuse.Records.compound_value
#print axioms QuantumLearning.Reset.Reuse.Records.event_dirac
