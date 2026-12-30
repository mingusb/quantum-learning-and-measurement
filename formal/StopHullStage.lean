import StopHullHistory
import StopCapPhysical

/-!
# One analytic stage and its continuation

The stage records which allowed endpoint was used. Its other outcomes
may be retained and used to choose later experiments. The explicit
rotation and filter construction realizes the sharp one-stage bound.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopHull
open StopTail StopCap

structure Stage (m : Menu ℝ) where
  test : Experiment
  index : test.Ω → ℕ
  q : ℕ → ℝ
  feasible : IsLaw m.count q
  range : ∀ y, index y < m.count
  lengths : ∀ y, test.lengths y = {m.grid.b (index y + 1)}
  duration : ∀ i < m.count, (∑ y, if index y = i then test.prob y 0 else 0) = q i
  bound : test.info ≤ response m.count m.total q ^ 2

namespace Stage

variable {m : Menu ℝ} {q : ℕ → ℝ} {t : ℕ} (e : Stage m)

theorem expected (b : ℕ → ℝ) :
    (∑ y, e.test.prob y 0 * b (e.index y + 1)) =
      ∑ i ∈ Finset.range m.count, e.q i * b (i + 1) := by
  calc
    _ = ∑ y, ∑ i ∈ Finset.range m.count,
          (if e.index y = i then e.test.prob y 0 else 0) * b (i + 1) := by
      refine sum_congr rfl fun y _ => ?_
      simp [ite_mul,e.range y]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_mul,e.duration i (mem_range.mp hi)]

/-- Later choices may depend on the entire observed record. -/
theorem continue_le (F : e.test.Ω → Experiment) (b : ℕ → ℝ)
    (hf : ∀ y, 0 < e.test.prob y 0 → (F y).info ≤ b (e.index y + 1)) :
    (e.test.bind F).info ≤ objective m.count m.total b e.q := by
  rw [Experiment.chain,objective,← e.expected]
  refine add_le_add e.bound (sum_le_sum fun y _ => ?_)
  rcases (e.test.nonneg y 0).eq_or_lt with he | hp
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hf y hp) hp.le

theorem continue_eq (F : ℕ → Experiment) (he : e.test.info = response m.count m.total e.q ^ 2) :
    (e.test.bind (fun y => F (e.index y + 1))).info =
      objective m.count m.total (fun j => (F j).info) e.q := by
  rw [Experiment.chain, he, objective, ← e.expected (fun j => (F j).info)]

/-- The conditional qubit filter with one rotation per interval. -/
def rotation (m : Menu ℝ) (ht : StopFilter.Last m.count q t) : Experiment where
  Ω := StopFilter.Record t
  finite := inferInstance
  prob := StopFilter.law (tail m.count q) (StopFilter.gates (width m.total)) t
  lengths := fun y => {m.grid.b (StopFilter.index y + 1)}
  nonneg := StopFilter.nonneg _ _ _
  total := StopFilter.normalized _ ht
  analytic := StopFilter.gates_analytic _ _

theorem rotation_info (m : Menu ℝ) (ht : StopFilter.Last m.count q t) :
    (rotation m ht).info = response m.count m.total q ^ 2 :=
  StopFilter.scalar_information ht (width m.total)

def filter (m : Menu ℝ) (ht : StopFilter.Last m.count q t) : Stage m where
  test := rotation m ht
  index := StopFilter.index
  q := q
  feasible := ht.law
  range := by
    rintro (i | b)
    · exact i.isLt.trans ht.lt
    · exact ht.lt
  lengths := fun _ => rfl
  duration := fun _ hi => StopFilter.duration_zero ht
    (StopFilter.gates_origin m.count (width m.total)) hi
  bound := (rotation_info m ht).le

theorem filter_exact (m : Menu ℝ) (ht : StopFilter.Last m.count q t) (F : ℕ → Experiment) :
    ((rotation m ht).bind (fun y => F (StopFilter.index y + 1))).info =
      objective m.count m.total (fun j => (F j).info) q :=
  (filter m ht).continue_eq F (rotation_info m ht)

theorem filter_supported (m : Menu ℝ) (ht : StopFilter.Last m.count q t)
    (y : StopFilter.Record t) (x : ℝ) (hp : 0 < (rotation m ht).prob y x) :
    StopFilter.index y < m.count ∧ 0 < q (StopFilter.index y) :=
  StopCap.record_support (StopFilter.gates (width m.total)) ht x y hp

end Stage

#print axioms Stage.expected
#print axioms Stage.continue_le
#print axioms Stage.continue_eq
#print axioms Stage.rotation_info
#print axioms Stage.filter_exact
#print axioms Stage.filter_supported

end QuantumLearning.StopHull
