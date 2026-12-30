import StopBridgeControlsSandwich
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
open Real
variable {d : ℝ → ℝ} {b ε : ℝ} {μ : ℝ → Measure ℝ}
abbrev Event := {s : Set ℝ // MeasurableSet s}

def cell (q : Bins Ω) (i : Ω) : Event := ⟨{x | q.index x = i},q.measurable i⟩

def event (s : Event) : Bins Bool where
  index x := by classical exact decide (x ∈ s.val)
  measurable i := by
    classical
    cases i
    · simp only [decide_eq_false_iff_not]
      exact s.prop.compl
    simp only [decide_eq_true_eq]
    exact s.prop

theorem cell_true (s : Event) : cell (event s) true = s := by
  ext
  simp [cell,event]

structure Meter (α : Type) [Fintype α] [DecidableEq α] where
  outcome : VectorMeasure ℝ (Mat α)
  positive : ∀ s, MeasurableSet s → (outcome s).PosSemidef
  total : outcome Set.univ = 1

def Meter.read (H : Meter α) (X : ℝ → Mat α) (s : Event) (x : ℝ) :=
  rp (H.outcome s.val) (X x)

theorem Meter.bins (H : Meter α) (q : Bins Ω) :
    POVM (fun i => H.outcome (cell q i).val) := by
  refine ⟨fun i => H.positive _ (cell q i).prop,?_⟩
  have hd : Pairwise (Function.onFun Disjoint (fun i => (cell q i).val)) := by
    intro i j h
    exact Set.disjoint_left.mpr (fun _ hi hj =>
      h ((show _ = i from hi).symm.trans hj))
  have hu : (⋃ i, (cell q i).val) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨q.index x,rfl⟩
  have hh := VectorMeasure.of_disjoint_iUnion (v:=H.outcome) (fun i => (cell q i).prop) hd
  rw [hu,H.total,tsum_fintype] at hh
  exact hh.symm

#print axioms cell_true
#print axioms Meter.bins
end Controls
end QuantumLearning.StopBridge.Circle
