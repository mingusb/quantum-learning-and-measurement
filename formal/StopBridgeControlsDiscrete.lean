import StopBridgeControlsExecution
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
variable {Q : Event → ℝ → ℝ}
open scoped Classical
variable {H : Ω → Mat α} {g : Ω → ℝ}
def record (P : Ω → ℝ → ℝ) (g : Ω → ℝ) (s : Event) (x : ℝ) :=
  ∑ i, if g i ∈ s.val then P i x else 0

def discrete (hh : POVM H) (g : Ω → ℝ) : Meter α where
  outcome := ∑ i, VectorMeasure.dirac (g i) (H i)
  positive s hs := by
    rw [FunLike.coe_sum,Finset.sum_apply]
    apply Matrix.posSemidef_sum
    intro i _
    by_cases hi : g i ∈ s
    · rw [VectorMeasure.dirac_apply_of_mem hs hi]
      exact hh.positive _
    rw [VectorMeasure.dirac_apply_of_notMem hi]
    exact .zero
  total := by
    rw [FunLike.coe_sum,Finset.sum_apply]
    simp only [VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _),hh.total]

theorem record_finish (X : ℝ → Mat α) (hh : POVM H) (g : Ω → ℝ) :
    record (fun y x => rp (H y) (X x)) g = (discrete hh g).read X := by
  funext s x
  unfold record Meter.read
  rw [rp_comm]
  change _ = pairMap (X x) ((∑ i, VectorMeasure.dirac (g i) (H i)) s.val)
  rw [FunLike.coe_sum,Finset.sum_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : g i ∈ s.val
  · rw [ite_eq_left hi,VectorMeasure.dirac_apply_of_mem s.prop hi]
    exact rp_comm _ _
  rw [ite_eq_right hi,VectorMeasure.dirac_apply_of_notMem hi,map_zero]

theorem record_merge [Fintype ι] (R : ι → Ω → ℝ → ℝ) (g : Ω → ℝ) :
    record (marginal R) g = marginal (fun i => record (R i) g) := by
  funext s x
  unfold record marginal
  rw [sum_comm (f:=fun i y => if g y ∈ s.val then R i y x else 0)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : g i ∈ s.val <;> simp [hi]

#print axioms record_finish
#print axioms record_merge
end Controls
end QuantumLearning.StopBridge.Circle
