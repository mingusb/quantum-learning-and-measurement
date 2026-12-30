import StopBridgeObservationChannel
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

structure Decision (Ω : Type) [MeasurableSpace Ω] where
  accept : Ω → ℝ
  measurable : Measurable accept
  valid : ∀ y, accept y ∈ Set.Icc (0:ℝ) 1

namespace Decision
variable (P : Decision Ω)

def weight (b : Bool) (y : Ω) := if b then P.accept y else 1 - P.accept y

theorem bounded (b : Bool) (y : Ω) : P.weight b y ∈ Set.Icc (0:ℝ) 1 := by
  cases b
  · exact ⟨sub_nonneg.mpr (P.valid y).2,sub_le_self _ (P.valid y).1⟩
  exact P.valid y

theorem observed (b : Bool) : Measurable (P.weight b) := by
  cases b
  · exact measurable_const.sub P.measurable
  exact P.measurable

theorem total (y : Ω) : P.weight true y + P.weight false y = 1 := by
  simp [weight]

end Decision

namespace Record
variable (W : Record Ω D n) (P : Decision Ω)

def coarse (b : Bool) := ∫ y, P.weight b y • W.density y ∂W.mass

theorem integrable_coarse (b : Bool) :
    Integrable (fun y => P.weight b y • W.density y) W.mass := by
  change Integrable (P.weight b • W.density) W.mass
  exact W.properties.1.bdd_smul (φ:=P.weight b) 1 (P.observed b).aestronglyMeasurable
    (Eventually.of_forall fun y => (Real.norm_of_nonneg (P.bounded b y).1).trans_le
      (P.bounded b y).2)

theorem coarse_positive (b : Bool) : (W.coarse P b).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (integral_nonneg_of_ae (Eventually.of_forall fun y =>
    ((W.properties.2.2.1 y).smul (P.bounded b y).1).nonneg))

theorem total_coarse : ∑ b, W.coarse P b = W.effect Set.univ := by
  rw [Fintype.sum_bool,coarse,coarse,← integral_add (W.integrable_coarse P true)
    (W.integrable_coarse P false),← W.properties.2.2.2 Set.univ MeasurableSet.univ,
    setIntegral_univ]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [← add_smul,P.total,one_smul])

theorem joint (P : Decision Ω) : JointTester (W.coarse P) where
  positive := W.coarse_positive P
  normalized C hc := by rw [W.total_coarse]; exact W.normalized C hc

#print axioms total_coarse
#print axioms joint
end Record
end Observations
end Phase.Certification.Integrated
