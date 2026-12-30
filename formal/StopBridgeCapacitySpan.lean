import StopBridgeCapacityWidths
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
open MeasurablePolicy MeasureTheory
open QuantumLearning.Reset.Reuse.Records
variable {W : Submodule ℝ (Θ → ℝ)}
def stage (f : Θ → Mat D) (W : Submodule ℝ (Θ → ℝ)) :=
  coordinates (choiOp ∘ f) * W

def family (f : Θ → Mat D) :
    List ℕ → Submodule ℝ (Θ → ℝ) → Submodule ℝ (Θ → ℝ)
  | [], W => stage f W
  | _::ks, W => family f ks (stage f W)

omit [DecidableEq D] in
theorem stage_fg (f : Θ → Mat D) (hw : W.FG) : (stage f W).FG :=
  (coordinates_fg _).mul hw

omit [DecidableEq D] in
theorem family_fg (f : Θ → Mat D) (ks : List ℕ) (hw : W.FG) : (family f ks W).FG := by
  induction ks generalizing W with
  | nil => exact stage_fg _ hw
  | cons k ks ih => exact ih (stage_fg _ hw)

omit [DecidableEq D] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem stage_mem (f : Θ → Mat D) (hx : Contains W X) (T : Operation (Entry D A) B) :
    Contains (stage f W) (evaluated f X T) :=
  ((contains (choiOp ∘ f)).tensor hx).push T

theorem Plan.contains (h : Plan f Ω ks X P) (hx : Contains W X) (y : Ω) :
    P y ∈ family f ks W := by
  induction h generalizing W with
  | @last A _ _ X C hc =>
    exact stage_mem f hx (C y) (read Unit)
  | @step A I _ _ _ k ks X C Q hc _ ih =>
    change (fun x => ∑ i, Q i y x) ∈ _
    rw [show (fun x => ∑ i, Q i y x) = ∑ i, Q i y by funext x; rw [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun i _ => ih i (stage_mem f hx (C i))

#print axioms family_fg
#print axioms stage_mem
#print axioms Plan.contains
end Phase.MemorySchedule.Capacity
