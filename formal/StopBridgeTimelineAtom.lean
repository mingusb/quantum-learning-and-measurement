import StopBridgeTimelineSchedule
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge.Timeline
open StopHull StopTail Prices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n k i j : ℕ} {F : Set (List ℕ)} {t u : Tree} {d : Choices} {c : ℕ → Tree}
  {a : ℕ → Gate E} {v : E} {p q : ℕ → ℝ} {D : Finset ℕ}
variable {l r : List ℕ}
open MeasurablePolicy.Secant.Menu (Available CompactMenus)
open MeasurablePolicy.Secant.Menu.Ordered.Feed (Realizable laboratory)
variable [FiniteDimensional ℝ E] {b : ℕ → Menu E} {g : E →L[ℝ] ℝ}
def point (i j : ℕ) : ℝ := if j = i then 1 else 0

theorem point_weight (hi : i ∈ D) : Weights D (point i) := by
  constructor
  · intro j _
    unfold point
    split <;> norm_num
  simp [point,hi]

theorem point_reach (hi : i ∈ D) (j : ℕ) :
    reach D (point i) j = if j < i then 1 else 0 := by
  unfold reach
  rw [sum_eq_single_of_mem i hi]
  · simp [point]
  intro t _ ht
  simp [point,ht]

omit [FiniteDimensional ℝ E] in
theorem point_signal (hi : i ∈ D) (hm : i ≤ m) :
    signal a k m v D (point i) = ∑ j ∈ range i, (a (k+j)).width v := by
  unfold signal
  rw [← sum_subset (range_mono hm)]
  · refine sum_congr rfl fun j hj => ?_
    rw [point_reach hi,ite_eq_left (mem_range.mp hj),Real.sqrt_one,mul_one]
  intro j _ hj
  rw [point_reach hi,ite_eq_right (mt mem_range.mpr hj),Real.sqrt_zero,mul_zero]

omit [FiniteDimensional ℝ E] in
theorem point_value (hi : i ∈ D) (hm : i ≤ m) (R : ℕ → ℝ) :
    payoff a k m v D R (point i) = (∑ j ∈ range i, (a (k+j)).width v)^2 + R i := by
  rw [payoff,point_signal hi hm]
  simp [point,ite_mul,hi]

def fixed (a : ℕ → Gate E) (j : ℕ) := Menu.single (a j)

theorem fixed_width (i : ℕ) : (fixed a i).width v = (a i).width v := Menu.single_width _ _

theorem fixed_available (a : ℕ → Gate E) (j : ℕ) : Available E (fixed a j) :=
  .fixed _ (Set.finite_singleton _)

#print axioms point_weight
#print axioms point_signal
#print axioms point_value
#print axioms fixed_available
end QuantumLearning.StopBridge.Timeline
