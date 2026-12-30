import LearnBridgeCombineSlice

/-!
# A coherent implementation for any finite weighted instrument and its continuations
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

namespace Witness

variable (S : Program ι H) (K : I → H →L[ℂ] F) (w : I → ℝ) (D : I → Witness ι F)
    (hw : ∀ i, 0 ≤ w i) (hK : ∑ i, w i • effect (K i) = (1:Op H))

variable (v : Hold ι H) (A : Budget ι G) (P : Spectrum ι M)

include hw hK in
theorem combine_run (h : a ≤ b) (h' : b ≤ c) :
    (combine S K w D b hw hK).run A P a c v =
      ∑ i, w i * (D i).run A P b c ((v.advance S a b).push (K i)) := by
  let X (i : I) := (D i).close b c ((v.advance S a b).push (K i))
  have hh := score_sum A P (fun i => (w i : ℂ)) (fun i => (X i).tested)
  rw [run,value,funext (test_split S K w D hw hK v h h')]
  refine Eq.trans (congrArg Complex.re hh) ?_
  rw [Complex.re_sum]
  exact sum_congr rfl fun i _ => by rw [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]; rfl

include hw hK in
theorem combine_bound (h : a ≤ b) (h' : b ≤ c) :
    ∑ i, w i * (D i).run A P b c ((v.advance S a b).push (K i)) ≤
      v.cap^2 * Real.exp (Receiver.growth M G) := by
  rw [← combine_run S K w D hw hK v A P h h']
  exact run_bound _ _ _ _ _ _

#print axioms combine_run
#print axioms combine_bound

end Witness
end During
end Wick
end QuantumLearning.Stationary
