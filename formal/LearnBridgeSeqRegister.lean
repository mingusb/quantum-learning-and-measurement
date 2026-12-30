import LearnBridgeSeqResponse
import LearnBridgeFockEmbed
import LearnBridgeDilation

/-!
# Retaining one operation from a fixed record on an enlarged register
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Subsequence
open Calibration.Subsequence Mesh
open scoped Classical
universe u
variable {T a : ℝ} {p q : ℕ} {X : Type*} {M : X → Device.{u} a} {z : ℕ → X}

open Stationary.Boson (divisor shrink shrink_small shrink_cancel)
open Stationary.Boson.Dilation (Cell Register store recover)
open Probe Setting Readout Volterra Joint Feedback
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {l b t r c : ℝ}

namespace Whole
open Stationary.Boson.Dilation renaming extract → read
variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]
    (S : Bath H 1) (W : H →L[ℂ] F) (U : Bath F 1)

def controls : (i : Bool) → Bath (Cell H F i) 1
  | false => S
  | true => U

def join (t : ℝ) : Bath (Register H F) 1 :=
  splice (store W) S t (controls S U)

theorem later (hu : t ≤ b) (i : Fin 3) (x : Register H F) :
    read W ((join S W U t).field i b x) = U.field i b (read W x) := by
  let V : Register H F →L[ℂ] F := exitAt (R := Cell H F) true
  change (divisor W : ℂ) • V _ = U.field i b ((divisor W : ℂ) • V x)
  rw [map_smul]
  have he : V ((join S W U t).field i b x) = U.field i b (V x) :=
    last_control (store W) S (controls S U) hu i x true
  rw [he]

theorem evolved (N : Bath E a) (ht : 0 ≤ t) (hr : t ≤ r) (x : Joint E H) :
    send (read W) (outgoing N (join S W U t) 0 r (send (store W).toContinuousLinearMap x)) =
      outgoing N U t r (send W (outgoing N S 0 t x)) := by
  unfold outgoing
  rw [evolve_split (interaction_generator _ _) ht hr,
    ← evolve_slide N S (join S W U t) _ ht (fun _ h => first_control (store W) S (controls S U) h.2),
    evolve_slide N _ U _ hr (fun _ h => later S W U h.1),send_comp,
    show (read W).comp (store W).toContinuousLinearMap = W from
      ContinuousLinearMap.ext (recover W)]

#print axioms evolved

end Whole

end Subsequence
end QuantumLearning.Control
