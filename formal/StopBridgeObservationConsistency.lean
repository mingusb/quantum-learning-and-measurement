import StopBridgeObservationLift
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

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [Fintype Y] in
theorem count_dominates (P : Measure Y) : P ≪ Measure.count := by
  intro s hs
  have he : s = ∅ := by
    by_contra hn
    obtain ⟨y,hy⟩ := Set.ne_empty_iff_nonempty.mp hn
    have h := measure_mono (μ:=Measure.count) (Set.singleton_subset_iff.mpr hy)
    rw [Measure.count_singleton,hs] at h
    exact one_ne_zero (le_bot_iff.mp h)
  rw [he,measure_empty]

theorem count_density (P : Measure Y) [IsFiniteMeasure P] (y : Y) :
    (P.rnDeriv Measure.count y).toReal = P.real {y} := by
  have h := Measure.setLIntegral_rnDeriv (count_dominates P) {y}
  rw [lintegral_singleton,Measure.count_singleton,mul_one] at h
  exact congrArg ENNReal.toReal h

theorem fidelity_finite (P Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    fidelity P Q = ∑ y, √(P.real {y}) * √(Q.real {y}) := by
  rw [dominated (count_dominates P) (count_dominates Q),compared,integral_count]
  simp only [count_density]

theorem consistency (ht : JointTester H) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    fidelity ((lift ht).distribution U) ((lift ht).distribution V) =
      affinity (law H U) (law H V) := by
  have hU := (lift ht).certain hu
  have hV := (lift ht).certain hv
  rw [fidelity_finite]
  simp only [gate_law ht _ hu,gate_law ht _ hv,affinity]

#print axioms fidelity_finite
#print axioms consistency
end Observations
end Phase.Certification.Integrated
