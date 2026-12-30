import LearnBridgeScoredPaths

/-!
# Linearity of the Wick sum under a finite weighted instrument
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

open Control (majorant majorant_sum)
open Readout (Budget)
variable (A : Budget ι G) (P : Spectrum ι M) {f g : List (Stamp ι) → ℂ}

theorem score_congr (h : ∀ L, Valid L → f L = g L) : score A P f = score A P g := by
  have hh (n : ℕ) (L : List (Stamp ι)) (hl : Valid L) :
      iterate A P f n L = iterate A P g n L := by
    induction n generalizing L with
    | zero => exact h L hl
    | succ n ih =>
      rw [iterate_succ,iterate_succ,Receiver.advance,Receiver.advance]
      refine sum_congr rfl fun v _ => congrArg (_ * ·) ?_
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ z ∂law, z ∈ area from
        ae_restrict_mem (Dual.triangle_measurable 0 1)] with z hz
      exact congrArg (_ * ·) (ih _ (hl.pair _ _ hz))
  exact tsum_congr fun n => congrArg (· / (n.factorial:ℂ)) (hh n [] valid_nil)

variable {I : Type} [Fintype I] (w : I → ℂ) {U : I → ℝ} {v : I → List (Stamp ι) → ℂ}

theorem insert_sum (hv : ∀ i, Tested (v i) (U i)) (a b : Slot ι) (L : List (Stamp ι)) :
    insertPair P a b (fun l => ∑ i, w i * v i l) L =
      ∑ i, w i * insertPair P a b (v i) L := by
  have he (z : Domain) : integrand P a b (fun l => ∑ i, w i * v i l) L z =
      ∑ i, w i * integrand P a b (v i) L z := by
    rw [integrand,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold insertPair
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => ((hv i).integrable P a b L).const_mul _)]
  simp_rw [integral_const_mul]

theorem iterate_sum (hv : ∀ i, Tested (v i) (U i)) (n : ℕ) :
    iterate A P (fun l => ∑ i, w i * v i l) n =
      fun l => ∑ i, w i * iterate A P (v i) n l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext l
    simp_rw [iterate_succ,ih,Receiver.advance,
      insert_sum P w (fun i => iterate_test A P (hv i) n),mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem score_sum (hv : ∀ i, Tested (v i) (U i)) :
    score A P (fun l => ∑ i, w i * v i l) = ∑ i, w i * score A P (v i) := by
  have hh (i : I) (_ : i ∈ univ) := (series A P (hv i)).hasSum.mul_left (w i)
  refine Eq.trans ?_ (hasSum_sum hh).tsum_eq
  exact tsum_congr fun n => by simp only [term,iterate_sum A P w hv,sum_div,mul_div_assoc]

#print axioms score_congr
#print axioms score_sum

end During
end Wick
end QuantumLearning.Stationary
