import PaperFigureReduction

/-!
# The number of distinct placements and the meaning of their exact sum
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def numberOfRuns : ℕ → ℕ → ℕ
  | 0,_ => 1
  | s+1,g => addFirst (fun a => numberOfRuns s (g-a)) (g+1)

lemma length_runs (s g : ℕ) : (runs s g).length = numberOfRuns s g := by
  induction s generalizing g with
  | zero => rfl
  | succ s ih =>
    rw [runs,List.length_flatMap,numberOfRuns,first_sum]
    simp only [List.length_map,ih]

theorem length_plot : plotValues.length = 12870 := by
  have h : numberOfRuns 8 8 = 12870 := by decide +kernel
  unfold plotValues schedules
  rw [List.length_map,List.length_map,length_runs,h]

def above (l : List ℝ) (k : ℕ) := (l.filter fun x => decide (k ≤ testR x)).length

def bulk (l : List ℝ) := (l.map fun x => 65536 ^ indexR x).sum

lemma above_cons (x : ℝ) (l : List ℝ) (k : ℕ) :
    above (x::l) k = (if k ≤ testR x then 1 else 0) + above l k := by
  by_cases h : k ≤ testR x <;> simp [above,h,add_comm]

lemma above_length (l : List ℝ) (k : ℕ) : above l k ≤ l.length :=
  List.length_filter_le _ _

theorem tally_structure (l : List ℝ) :
    tally l = l.length + 65536 * (above l 2815 + 65536 * (above l 2825 +
      65536 * (above l 4465 + 65536 * (above l 4475 + 65536 * bulk l)))) := by
  induction l with
  | nil => simp [tally,above,bulk]
  | cons x l ih =>
    rw [show tally (x :: l) = stampR x + tally l by simp [tally],ih]
    simp only [above_cons,List.length_cons,stampR,stamp,bulk,List.map_cons,List.sum_cons]
    ring

lemma unpair {x y l r : ℕ} (hx : x < 65536) (hl : l < 65536)
    (h : x+65536*y = l+65536*r) : x = l ∧ y = r := by
  omega

end Phase.MemorySchedule.Timing.Figure

#print axioms Phase.MemorySchedule.Timing.Figure.length_runs
#print axioms Phase.MemorySchedule.Timing.Figure.length_plot
#print axioms Phase.MemorySchedule.Timing.Figure.above_cons
#print axioms Phase.MemorySchedule.Timing.Figure.above_length
#print axioms Phase.MemorySchedule.Timing.Figure.tally_structure
#print axioms Phase.MemorySchedule.Timing.Figure.unpair
