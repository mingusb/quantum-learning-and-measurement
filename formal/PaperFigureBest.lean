import PaperFigureMedian

/-!
# The largest precision fraction in the exhaustive distribution
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def lastOfPlot (l : List ℝ) (hn : l.length = 12870) := sample l 12869 (by omega)

theorem last_is_best (l : List ℝ) (hn : l.length = 12870) :
    lastOfPlot l hn ∈ l ∧ ∀ x ∈ l, x ≤ lastOfPlot l hn := by
  have h := (ranked_perm l).length_eq
  have hr : 12869 < (ranked l).length := by omega
  refine ⟨(ranked_perm l).mem_iff.mp (List.mem_iff_getElem.mpr ⟨12869,hr,rfl⟩),?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ((ranked_perm l).mem_iff.mpr hx)
  exact get_mono (ranked_mono l) hi hr (by omega)

theorem rounded_best (l : List ℝ) (hn : l.length = 12870)
    (ha : above l 4465 = 2) (hb : above l 4475 = 0) :
    4465/10000 ≤ lastOfPlot l hn ∧ lastOfPlot l hn < 4475/10000 := by
  have h₁ := sample_test l (n:=12869) (by omega) (m:=4465) (by decide)
  have h₂ := sample_test l (n:=12869) (by omega) (m:=4475) (by decide)
  simp only [Nat.cast_ofNat] at h₁ h₂
  exact ⟨h₁.mpr (by rw [hn,ha]; omega),lt_of_not_ge (mt h₂.mp (by rw [hn,hb]; omega))⟩

theorem best_figure :
    ∃ x ∈ plotValues, (∀ y ∈ plotValues, y ≤ x) ∧ 4465/10000 ≤ x ∧ x < 4475/10000 :=
  ⟨lastOfPlot plotValues length_plot,(last_is_best plotValues length_plot).1,
    (last_is_best plotValues length_plot).2,
    rounded_best plotValues length_plot plot_counts.2.2.1 plot_counts.2.2.2.1⟩

end Phase.MemorySchedule.Timing.Figure

#print axioms Phase.MemorySchedule.Timing.Figure.last_is_best
#print axioms Phase.MemorySchedule.Timing.Figure.rounded_best
#print axioms Phase.MemorySchedule.Timing.Figure.best_figure
