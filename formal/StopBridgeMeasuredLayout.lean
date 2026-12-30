import StopBridgeMeasuredTotal
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
open WordFamily StopHull StopTail
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq α] {T : Layout E}
def source (b : Block E) (i : Fin b.count) (x : E) : Mat (b.rows i) :=
  Stream.tensor (onWord (Tester.calls b.grid i) (fun j => Unitary.matrix ((b.gates j).U x)))

theorem source_contains (b : Block E) {A : Fin b.count → Type}
    (C : ∀ i, Operation (b.rows i) (A i)) (i : Fin b.count) :
    Contains (coordinates (source b i)) (b.output C i) :=
  (contains (source b i)).push (C i)

/-- Every finite archive at the same layout has its entire response
in one finite-dimensional function space. Branch registers can vary. -/
def responses : Layout E → Submodule ℝ (E → ℝ) → Submodule ℝ (E → ℝ)
  | .done, W => W
  | .node b c, W => ⨆ i, responses (c i) (W * coordinates (source b i))

theorem responses_fg (T : Layout E) (hw : W.FG) : (responses T W).FG := by
  induction T generalizing W with
  | done => exact hw
  | node b _ ih =>
    exact Submodule.fg_iSup _ fun i => ih i (hw.mul (coordinates_fg (source b i)))

theorem response (h : Archive Ω T X P) (hx : Contains W X) (y : Ω) :
    P y ∈ responses T W := by
  induction h generalizing W with
  | measure Z hh => exact hx.read _
  | @process α I _ _ _ A _ _ C t X P hc _ ih =>
    change (fun x => ∑ i, P i y x) ∈ _
    rw [show (fun x => ∑ i, P i y x) = ∑ i, P i y by funext x; rw [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun i _ => ih i (hx.push (C i))
  | @step α _ _ b A _ _ C child X P hc _ ih =>
    change (fun x => ∑ i, P i y x) ∈ _
    rw [show (fun x => ∑ i, P i y x) = ∑ i, P i y by funext x; rw [Finset.sum_apply],responses]
    exact Submodule.sum_mem _ fun i _ =>
      (le_iSup (fun j => responses (child j) (W * coordinates (source b j))) i) (ih i (hx.tensor (source_contains b C i)))

#print axioms responses_fg
#print axioms response
end MeasurablePolicy
end QuantumLearning.StopBridge
