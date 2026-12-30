import LearnBridgeLineBinary

/-!
# A finite partition of a measurable detector
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}
open Readout (Budget)
open Control.Feedback (Stack exitAt enter branches exit_branches branches_small multiplex small_comp)
open Control.Probe (Op)
variable {I : Type} [Fintype I]

open ProbabilityTheory Calibration
open Control.Feedback (comp_apply real_integrable real_integral mix_vanishing)
variable {X : Type} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {D : X → Spectrum ι M} {A : Budget ι G} {μ : X → Measure Ω} {ν : Measure Y}
    {l r : ℝ} [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]
    {v : Hold ι H} {V J : Type} [Fintype V] [Fintype J]


open Control.Readout (state_one state_effect)

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] in
theorem detector_cells (B : Detector Ω H F) (f : Ω → V)
    (hf : ∀ j, MeasurableSet (f ⁻¹' {j})) (x : H) :
    ∑ j, ‖B.branch (f ⁻¹' {j}) x‖^2 = ‖x‖^2 := by
  have hp (W : H →L[ℂ] F) : 0 ≤ state x (effect W) := by
    rw [state_effect]
    exact sq_nonneg _
  have hd : Pairwise (Function.onFun Disjoint (fun j => f ⁻¹' {j})) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  have hu : (⋃ j, f ⁻¹' {j}) = Set.univ := by
    rw [← Set.preimage_iUnion,Set.iUnion_of_singleton,Set.preimage_univ]
  have he := measure_iUnion (μ := B.law (state x) hp) hd hf
  rw [hu,B.law_univ,state_one,tsum_fintype] at he
  simp_rw [B.law_apply (state x) hp (hf _),state_effect] at he
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)] at he
  have hh := congrArg ENNReal.toReal he.symm
  rwa [ENNReal.toReal_ofReal (sum_nonneg fun j _ => sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)] at hh

def cells (B : Detector Ω H F) (f : Ω → V) (hf : ∀ j, MeasurableSet (f ⁻¹' {j})) :
    Lines.Readout H F V :=
  ⟨fun j => B.branch (f ⁻¹' {j}),detector_cells B f hf⟩

structure Bundle (ι H V : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype V] where
  core : Witness ι H
  read : Lines.Readout core.R core.Y V

namespace Bundle
variable (W : Bundle ι H V)

def atCell (j : V) : Witness ι H :=
  { W.core with
    accept := W.read.test j
    small := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun x => by rw [one_mul]; exact W.read.small j x) }

def single (S : Program ι H) (B : Lines.Readout H F V) : Bundle ι H V where
  core := Witness.single S (0 : H →L[ℂ] F) (by simp)
  read := B

omit [FiniteDimensional ℂ F] in
theorem single_run (S : Program ι H) (B : Lines.Readout H F V) (j : V) :
    ((single S B).atCell j).run A P l r v = value A P ((v.advance S l r).push (B.test j)) :=
  rfl

#print axioms detector_cells
#print axioms single_run

end Bundle
end During
end Wick
end QuantumLearning.Stationary
