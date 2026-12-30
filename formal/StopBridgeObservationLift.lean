import StopBridgeObservationPayoff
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

theorem finite_integral (H : Y → Mat (Slots n D)) : Integrable H Measure.count :=
  integrable_count_iff.mpr (hasSum_fintype _).summable

def lift (ht : JointTester H) : Record Y D n where
  effect := Measure.count.withDensityᵥ H
  positive s hs := by
    rw [withDensityᵥ_apply (finite_integral H) hs]
    exact Matrix.nonneg_iff_posSemidef.mp (integral_nonneg_of_ae
      (Eventually.of_forall fun y => (ht.positive y).nonneg))
  normalized C hc := by
    rw [withDensityᵥ_apply (finite_integral H) MeasurableSet.univ,
      setIntegral_univ,integral_count]
    exact ht.normalized C hc

theorem singleton_effect (ht : JointTester H) (y : Y) :
    (lift ht).effect {y} = H y := by
  rw [lift,withDensityᵥ_apply (finite_integral H) (measurableSet_singleton _),
    ← integral_indicator (measurableSet_singleton _),integral_count]
  rw [Finset.sum_eq_single y]
  · simp
  · exact fun x _ hx => Set.indicator_of_notMem hx _
  simp

theorem singleton_law (ht : JointTester H) (y : Y)
    {J : Mat (D × D)} (hj : Channel J) :
    ((lift ht).assigned J).real {y} = rp (H y) (copies n J) := by
  rw [measureReal_def,Record.assigned,(lift ht).query_apply (fun _ => hj)
    (measurableSet_singleton y),singleton_effect]
  exact ENNReal.toReal_ofReal (rp_nonneg (ht.positive y) (tensor_psd _ fun _ => hj.1))

theorem gate_law (ht : JointTester H) (y : Y) (hu : Uᴴ * U = 1) :
    ((lift ht).distribution U).real {y} = law H U y := by
  rw [← (lift ht).unitary]
  exact singleton_law ht y (unitary_channel U hu)

#print axioms singleton_effect
#print axioms singleton_law
#print axioms gate_law
end Observations
end Phase.Certification.Integrated
