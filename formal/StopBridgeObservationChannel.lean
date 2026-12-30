import StopBridgeObservationGeneral
import StopBridgeKnownIdentities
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

namespace Record
variable (W : Record Ω D n) {t₀ : Set Ω}

def evaluate (J : Mat (Slots n D)) : Mat (Slots n D) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (IsLinearMap.mk'
    (fun G : Mat (Slots n D) => rp G J) (by
      constructor <;> intros <;> simp [rp,Matrix.add_mul]))

def queries (C : Fin n → Mat (D × D)) :=
  W.mass.withDensity (fun y => ENNReal.ofReal (rp (W.density y) (tensor C)))

def assigned (J : Mat (D × D)) := W.queries (fun _ => J)

theorem integrable (J : Mat (Slots n D)) : Integrable (fun y => rp (W.density y) J) W.mass :=
  (evaluate J).integrable_comp W.properties.1

theorem query_apply {C : Fin n → Mat (D × D)}
    (hc : ∀ i, Channel (C i)) (ht : MeasurableSet t₀) :
    W.queries C t₀ = ENNReal.ofReal (rp (W.effect t₀) (tensor C)) := by
  rw [queries,withDensity_apply _ ht,← ofReal_integral_eq_lintegral_ofReal
    (W.integrable (tensor C)).integrableOn (Eventually.of_forall fun y =>
      rp_nonneg (W.properties.2.2.1 y) (tensor_psd _ (fun i => (hc i).1)))]
  change ENNReal.ofReal (∫ y in t₀, evaluate (tensor C) (W.density y) ∂W.mass) = _
  rw [(evaluate (tensor C)).integral_comp_comm W.properties.1.integrableOn,W.properties.2.2.2 t₀ ht]
  rfl

theorem query_law {C : Fin n → Mat (D × D)} (hc : ∀ i, Channel (C i)) :
    IsProbabilityMeasure (W.queries C) := by
  constructor
  rw [W.query_apply hc MeasurableSet.univ,rp,W.normalized C hc,Complex.one_re,ENNReal.ofReal_one]

theorem unitary (U : Mat D) : W.assigned (choiOp U) = W.distribution U := by
  simp only [assigned,queries,distribution,probability_eq,copies]

#print axioms query_apply
#print axioms query_law
#print axioms unitary
end Record
end Observations
end Phase.Certification.Integrated
