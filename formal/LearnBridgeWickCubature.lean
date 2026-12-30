import LearnBridgeWickHistory

/-!
# Exact finite realization on any prescribed family of spectra and any final event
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
    {v : Hold ι H}

omit [FiniteDimensional ℂ F] in
theorem Realized.mix [IsProbabilityMeasure ν] (S : Program ι H)
    (I : Instrument ν H F) (K : X → Kernel Y Ω)
    (h : ∀ y, Realized D A r b ((v.advance S l b).push (I.stack y)) (fun x => K x y))
    (x : X) : IsFiniteMeasure (K x ∘ₘ ν) where
  measure_univ_lt_top := by
    rw [comp_apply _ _ MeasurableSet.univ]
    refine (lintegral_mono (branch_bound S I K h x)).trans_lt ?_
    exact (I.weight_integrable.mul_const _).lintegral_lt_top

theorem Tree.realized (h : Tree D A r l v μ) : Realized D A r l v μ := by
  induction h with
  | endAt _ v S B hf law =>
    refine ⟨hf,fun z s hs => ?_⟩
    exact ⟨Witness.single S (B.branch s) (B.small hs),fun i => (law (z i) s hs).symm⟩
  | @branch H F _ _ _ _ _ _ _ _ l b hl hr v S Y _ ν _ I K tail ih =>
    have hf := Realized.mix S I K ih
    refine ⟨hf,?_⟩
    intro J hJ z s hs
    let q : Y → J → ℝ := fun y i => (K (z i) y).real s
    have hq (i : J) : Integrable (fun y => q y i) ν := real_integrable _ hs (hf (z i))
    obtain ⟨n,c,w,hw,hA,he⟩ := I.quadrature (q := q) hq
    choose W hW using fun j => (ih (c j)).reduce z hs
    refine ⟨Witness.combine S (fun j => I.stack (c j)) w W b hw hA,fun i => ?_⟩
    rw [Witness.combine_run _ _ _ _ _ _ _ _ _ hl hr]
    refine Eq.trans (b := ∑ j, w j * q (c j) i) ?_ ((he i).trans
      (real_integral _ _ hs (fun y => (ih y).finite (z i))))
    exact sum_congr rfl (fun j _ => congrArg (w j * ·) (hW j i))

#print axioms Realized.mix
#print axioms Tree.realized

end During
end Wick
end QuantumLearning.Stationary
