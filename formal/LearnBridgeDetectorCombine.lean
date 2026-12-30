import LearnBridgeDetectorCells

/-!
# A single coherent program with one simultaneous readout on all cells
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


namespace Bundle
variable (S : Program ι H) (K : I → H →L[ℂ] F) (w : I → ℝ) (Z : I → Bundle ι F V)
    (hw : ∀ i, 0 ≤ w i) (hK : ∑ i, w i • effect (K i) = (1:Op H))

def combinedRead :
    Lines.Readout (Stack (fun i => (Z i).core.R)) (Stack (fun i => (Z i).core.Y)) V where
  test j := branches fun i => (Z i).read.test j
  total x := by
    simp only [Stack,PiLp.norm_sq_eq_of_L2]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (Z i).read.total (exitAt i x)

def combine (b : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hK : ∑ i, w i • effect (K i) = (1:Op H)) : Bundle ι H V where
  core := Witness.combine S K w (fun i => (Z i).core) b hw hK
  read := combinedRead Z

include hw hK in
omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] in
theorem combine_run (v : Hold ι H) (A : Budget ι G) (P : Spectrum ι M)
    (h : l ≤ b) (h' : b ≤ r) (j : V) :
    ((combine S K w Z b hw hK).atCell j).run A P l r v =
      ∑ i, w i * ((Z i).atCell j).run A P b r ((v.advance S l b).push (K i)) :=
  Witness.combine_run S K w (fun i => (Z i).atCell j) hw hK v A P h h'

#print axioms combinedRead
#print axioms combine_run

end Bundle
end During
end Wick
end QuantumLearning.Stationary
