import PaperFigureValues
import PaperFigureColumns

/-!
# The real intervals and counts of all 26 bars in Figure 3a
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

theorem plot_histogram :
    (List.range 26).map (fun i => atIndex plotValues (24+i)) =
      [0,0,11,402,1659,2575,2577,1884,1335,947,488,394,250,101,66,97,27,16,8,25,2,1,1,2,2,0] := by
  have h : plotValues.length < 65536 := by rw [length_plot]; decide
  have hv := plot_counts.2.2.2.2
  simp_rw [index_digit h,hv]
  decide +kernel

theorem bin_interval (i : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    indexR x = 24+i ↔ (143+6*(i:ℝ))/650 ≤ x ∧ x < (149+6*(i:ℝ))/650 := by
  have hp : 0 ≤ (650*x+1)/6 := by positivity
  constructor
  · intro he
    have h₁ := Nat.floor_le hp
    have h₂ := Nat.lt_floor_add_one ((650*x+1)/6)
    unfold indexR at he
    rw [he] at h₁ h₂
    push_cast at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  rintro ⟨h₁,h₂⟩
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.floor_lt hp).mpr
    push_cast
    linarith only [h₂]
  apply Nat.le_floor
  push_cast
  linarith only [h₁]

lemma value_nonnegative {x : ℝ} (h : x ∈ plotValues) : 0 ≤ x := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
  exact le_trans (sq_nonneg _) (fraction_bounds hl).1

def histogramBin (l : List ℝ) (i : ℕ) :=
  (l.filter fun x => decide ((143+6*(i:ℝ))/650 ≤ x ∧ x < (149+6*(i:ℝ))/650)).length

theorem histogramBin_eq (i : ℕ) :
    histogramBin plotValues i = atIndex plotValues (24+i) := by
  unfold histogramBin atIndex
  congr 1
  apply List.filter_congr
  intro x hx
  simp only [bin_interval i x (value_nonnegative hx)]

theorem figure_three_a :
    (List.range 26).map (histogramBin plotValues) =
      [0,0,11,402,1659,2575,2577,1884,1335,947,488,394,250,101,66,97,27,16,8,25,2,1,1,2,2,0] := by
  rw [funext histogramBin_eq]
  exact plot_histogram

end Phase.MemorySchedule.Timing.Figure

#print axioms Phase.MemorySchedule.Timing.Figure.plot_histogram
#print axioms Phase.MemorySchedule.Timing.Figure.bin_interval
#print axioms Phase.MemorySchedule.Timing.Figure.value_nonnegative
#print axioms Phase.MemorySchedule.Timing.Figure.histogramBin_eq
#print axioms Phase.MemorySchedule.Timing.Figure.figure_three_a
