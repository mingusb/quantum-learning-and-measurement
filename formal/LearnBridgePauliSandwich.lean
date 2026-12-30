import LearnBridgePauliDistance

/-!
# Operational comparison for the actual three Pauli couplings
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

open Feedback (Instrument outgoing)
open Cq (Post)
open Readout (Detector)
open ProbabilityTheory
universe u
variable {Z : Type*} {M : Z → Device.{u} a} {d n : ℕ}
    {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I : Type} [Fintype I] [DecidableEq I]
    {P : Z → Cq.State Ω I} {μ : Z → Measure Ω}
    [FiniteDimensional ℂ H] {v : ∀ x, Joint (M x).E (Q H)}
variable (x y z : Z)

theorem receiver (ha : 0 < a) (hT : 0 ≤ T) (M : Z → Device.{u} a) (R : Drive H) :
    Density.half (Density.finalKet (M x) T R.system) (Density.finalKet (M y) T R.system) ≤
      distance T M x y := by
  rw [← Cq.release_half () _ _
    ((Density.final_norm (M x) hT R.system).trans (Density.final_norm (M y) hT R.system).symm)]
  exact (terminal M R hT).le x y ha hT

theorem lower (ha : 0 < a) (hT : 0 ≤ T) (M : Z → Device.{u} a) :
    Device.bitDist T (M x) (M y) ≤ distance T M x y := by
  refine oneBit_le (nonnegative x y ha hT M) fun B => ?_
  rw [Laboratory.mixture B _ ha.le,Laboratory.mixture B _ ha.le]
  refine B.setting.plans.avg_bound fun L => ?_
  let R := Laboratory.build B.quadrature L
  exact (Density.born_le_half (M x) (M y) ha hT R.setting).trans
    (receiver x y ha hT M R.drive)

theorem operational (ha : 0 < a) (hT : 0 ≤ T) :
    Operational T (distance T (id (α := Device.{u} a))) :=
  ⟨fun x y => le_antisymm (reverse x y ha hT id) (reverse y x ha hT id),
    fun x y z => triangle x y z ha hT id,
    fun x y => lower x y ha hT id,
    fun x y => (upper x y ha hT id).trans ((Policy.metric_operational ha hT).upper _ _)⟩

theorem inverse (ha : 0 < a) (hT : 0 < T) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ U V : Device.{u} a, Device.bitDist T U V ≤ δ →
      Device.bitDist T U V ≤ distance T id U V ∧ distance T id U V ≤ modulus δ := by
  filter_upwards [uniform_inverse.{u} ha hT] with δ h
  intro U V hb
  have hh := operational.{u} ha hT.le
  exact ⟨hh.lower U V,h U V _ hb (hh.truncation ha hT.le U V)⟩

theorem zero (ha : 0 < a) (hT : 0 < T) (U V : Device.{u} a) :
    distance T id U V = 0 ↔ Device.bitDist T U V = 0 :=
  (operational ha hT.le).zero ha hT

#print axioms lower
#print axioms operational
#print axioms inverse
#print axioms zero

end Actual
end Spin
end QuantumLearning.Control
