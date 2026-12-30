import StopBridgeObservationRaw
import StopBridgeDominated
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

structure Discrete (F : Z → Mat (Slots n D)) : Prop where
  positive : ∀ y, (F y).PosSemidef
  normalized : ∀ C : Fin n → Mat (D × D), (∀ i, Channel (C i)) →
    (∑' y, (F y * tensor C).trace) = 1

theorem depolarizing (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    Channel ((Fintype.card D:ℝ)⁻¹ • (1:Mat (D × D))) := by
  refine ⟨Matrix.PosSemidef.one.smul (by positivity),?_⟩
  have he (R : Mat (D × D)) (c : ℝ) : traceOut (c • R) = c • traceOut R := by
    ext i j
    simp [traceOut,smul_sum]
  have hd : (Fintype.card D:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [he,traceOut_one]
  ext i j
  simp [Complex.real_smul,hd]

theorem copies_mixed (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) :
    tensor (M:=n) (fun _ => (Fintype.card D:ℝ)⁻¹ • (1:Mat (D × D))) =
      ((Fintype.card D:ℝ)⁻¹)^n • (1:Mat (Slots n D)) := by
  change copies n _ = _
  rw [copies_smul,copies_one]

theorem trace_bound (hp : M.PosSemidef) : ‖M‖ ≤ M.trace.re := by
  have h := Phase.Radius.opnorm_le_trace M
  rwa [QuantumLearning.Block.Lower.traceNorm,CFC.abs_of_nonneg M hp.nonneg] at h

#print axioms depolarizing
#print axioms copies_mixed
#print axioms trace_bound
end Observations
end Phase.Certification.Integrated
