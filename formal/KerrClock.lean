import KerrLapse

/-!
# Inversion and the speed of the inward radial coordinate
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000


def elapsed (a R e l q : ℝ) (z : ℝ → ℝ) := primitive (lapse a R e l q z)
def arrival (a R e l q : ℝ) (z : ℝ → ℝ) := elapsed a R e l q z (length a R)
def path (s : Set ℝ) (a R e l q : ℝ) (z : ℝ → ℝ) := solve s (lapse a R e l q z)
def position (s : Set ℝ) (a R e l q : ℝ) (z : ℝ → ℝ) (t : ℝ) :=
  R - path s a R e l q z t
def speed (s : Set ℝ) (a R e l q : ℝ) (z : ℝ → ℝ) (t : ℝ) :=
  -(lapse a R e l q z (path s a R e l q z t))⁻¹
variable {a R e l q x t : ℝ} {s : Set ℝ} {z : ℝ → ℝ}

theorem arrival_pos (p : Permit a R e l q) (d : Interval a R e l q s)
    (c : ContinuousOn z s) : 0 < arrival a R e l q z := by
  have h := primitive_strict (lapse_ok d c) d.zero d.last (length_pos p)
  rw [prim_zero] at h
  exact h

theorem clock (p : Permit a R e l q) (d : Interval a R e l q s)
    (c : ContinuousOn z s) (ht : t ∈ Icc 0 (arrival a R e l q z)) :
    path s a R e l q z t ∈ Icc 0 (length a R) ∧ path s a R e l q z t ∈ s ∧
    elapsed a R e l q z (path s a R e l q z t) = t :=
  solve_range (lapse_ok d c) d.zero d.last (length_pos p).le (by rw [prim_zero]; exact ht)

theorem at_distance (d : Interval a R e l q s) (c : ContinuousOn z s) (hx : x ∈ s) :
    path s a R e l q z (elapsed a R e l q z x) = x := solve_at (lapse_ok d c) hx

theorem clock_deriv (d : Interval a R e l q s) (c : ContinuousOn z s)
    (hx : path s a R e l q z t ∈ s) (g : elapsed a R e l q z (path s a R e l q z t) = t) :
    HasDerivAt (path s a R e l q z) (lapse a R e l q z (path s a R e l q z t))⁻¹ t := by
  have h := solve_rate (lapse_ok d c) hx
  unfold elapsed at g
  rwa [g] at h

theorem radial_deriv (p : Permit a R e l q) (d : Interval a R e l q s)
    (c : ContinuousOn z s) (ht : t ∈ Icc 0 (arrival a R e l q z)) :
    HasDerivAt (position s a R e l q z) (speed s a R e l q z t) t := by
  obtain ⟨_,hx,g⟩ := clock p d c ht
  exact (clock_deriv d c hx g).const_sub R

end QuantumLearning.Tidal.Flow.Infall

#print axioms QuantumLearning.Tidal.Flow.Infall.arrival_pos
#print axioms QuantumLearning.Tidal.Flow.Infall.clock
#print axioms QuantumLearning.Tidal.Flow.Infall.at_distance
#print axioms QuantumLearning.Tidal.Flow.Infall.clock_deriv
#print axioms QuantumLearning.Tidal.Flow.Infall.radial_deriv

