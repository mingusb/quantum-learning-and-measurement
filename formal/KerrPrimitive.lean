import KerrInvert
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratures in a regular chart
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open MeasureTheory

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t
def solve (s : Set ℝ) (f : ℝ → ℝ) := Function.invFunOn (primitive f) s
structure Domain (s : Set ℝ) : Prop where
  op : IsOpen s
  cv : Convex ℝ s
  zero : 0 ∈ s
structure Regular (s : Set ℝ) (f : ℝ → ℝ) : Prop extends Domain s where
  cont : ContinuousOn f s
  pos : ∀ x ∈ s, 0 < f x

variable {s : Set ℝ} {f : ℝ → ℝ} {x : ℝ}

theorem prim_zero (f : ℝ → ℝ) : primitive f 0 = 0 := by simp [primitive]

theorem primitive_rate (d : Domain s) (c : ContinuousOn f s) (hx : x ∈ s) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (c.mono (d.cv.ordConnected.uIcc_subset d.zero hx)).intervalIntegrable
    (c.stronglyMeasurableAtFilter d.op x hx) (c.continuousAt (d.op.mem_nhds hx))

theorem primitive_cont (d : Domain s) (c : ContinuousOn f s) :
    ContinuousOn (primitive f) s :=
  continuousOn_of_forall_continuousAt fun _ hx => (primitive_rate d c hx).continuousAt

theorem primitive_strict (h : Regular s f) : StrictMonoOn (primitive f) s := by
  apply strictMonoOn_of_deriv_pos h.cv (primitive_cont h.toDomain h.cont)
  intro t ht
  have h' := interior_subset ht
  rw [(primitive_rate h.toDomain h.cont h').deriv]
  exact h.pos t h'

theorem solve_at (h : Regular s f) (hx : x ∈ s) :
    solve s f (primitive f x) = x := invert_value (primitive_strict h) hx

theorem solve_zero (h : Regular s f) : solve s f 0 = 0 := by
  simpa only [prim_zero] using solve_at h h.zero

theorem solve_rate (h : Regular s f) (hx : x ∈ s) :
    HasDerivAt (solve s f) (f x)⁻¹ (primitive f x) :=
  invert_rate (primitive_cont h.toDomain h.cont) (primitive_strict h)
    (h.op.mem_nhds hx) (primitive_rate h.toDomain h.cont hx) (h.pos x hx).ne'

theorem solve_range (h : Regular s f) {x y t : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≤ y) (ht : t ∈ Icc (primitive f x) (primitive f y)) :
    solve s f t ∈ Icc x y ∧ solve s f t ∈ s ∧ primitive f (solve s f t) = t := by
  have sub := h.cv.ordConnected.out hx hy
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc hxy ((primitive_cont h.toDomain h.cont).mono sub) ht
  rw [← e,solve_at h (sub ha)]
  exact ⟨ha,sub ha,rfl⟩

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.prim_zero
#print axioms QuantumLearning.Tidal.Flow.primitive_rate
#print axioms QuantumLearning.Tidal.Flow.primitive_cont
#print axioms QuantumLearning.Tidal.Flow.primitive_strict
#print axioms QuantumLearning.Tidal.Flow.solve_at
#print axioms QuantumLearning.Tidal.Flow.solve_zero
#print axioms QuantumLearning.Tidal.Flow.solve_rate
#print axioms QuantumLearning.Tidal.Flow.solve_range

