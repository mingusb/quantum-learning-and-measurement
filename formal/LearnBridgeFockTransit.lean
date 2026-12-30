import LearnBridgeFockTransfer
import LearnBridgeBranchRun

/-!
# Evolving a time slice of an arbitrary program with an accessible register
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)

open Wick During
open Wick.Readout (Budget)
open QuantumLearning.Control.Readout (Detector effect state)
open QuantumLearning.Control.Feedback (Instrument action_slide send_comp exitAt enter Stack small_comp)
variable {ι : Type} [Fintype ι] {M G s d : ℝ}
    (A : Budget ι G) (P : Spectrum ι M) (S : Program ι H)

def blank : Receiver ι H G where
  input := 0
  initial := by simp
  observe := 0
  contraction := by simp
  field := S.field
  strong := S.strong
  hermitian := S.hermitian
  small := S.small
  strength := A.strength
  nonneg := A.nonneg
  total := A.total

def transit (s t : ℝ) := (spectral P (blank A S)).travel s t

theorem transit_split (ht : 0 ≤ t) (s r : ℝ) :
    transit A P S s r = transit A P S t r * transit A P S s t :=
  (spectral P (blank A S)).travel_split ht _ _

theorem transit_norm (hs : 0 ≤ s) (ht : 0 ≤ t)
    (v : Joint (Space P.Space) H) : ‖transit A P S s t v‖ = ‖v‖ :=
  (spectral P (blank A S)).travel_norm hs ht v

theorem transit_move (U : Program ι F) (W : H →L[ℂ] F)
    (hs : 0 ≤ s) (ht : s ≤ t)
    (hw : ∀ i u, u ∈ Set.Ico s t → ∀ x, W (S.field i u x) = U.field i u (W x))
    (v : Joint (Space P.Space) H) :
    send W (transit A P S s t v) = transit A P U s t (send W v) := by
  refine (spectral P (blank A S)).travel_move (spectral P (blank A U)) (send W) hs ht ?_ v
  intro k u hu x
  change send W (motion P (blank A S) k u x) = motion P (blank A U) k u (send W x)
  simp only [motion,coupling,blank,sum_apply,map_sum,smul_apply,map_smul]
  refine congrArg (-Complex.I • ·) (sum_congr rfl fun i _ => ?_)
  rw [action_slide _ _ (U.field i u) W (hw i u hu)]

theorem transit_prepared {u : H} (hu : ‖u‖ = 1) (B : H →L[ℂ] F) (hb : ‖B‖ ≤ 1) :
    transit A P S 0 1 (atom (vacuum P.Space) u) =
      prepared P (S.receiver A hu B hb) := by
  rw [transit,Tower.travel_full]
  exact tendsto_nhds_unique ((spectral P (blank A S)).converges zero_le_one _)
    (strong_vacuum P (S.receiver A hu B hb))

#print axioms transit_move
#print axioms transit_prepared

end Boson
end QuantumLearning.Stationary
