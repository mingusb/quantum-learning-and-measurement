import StopBridgeIntervals
import StopBridgeArchive

/-!
# Finite qubit filters are quantum prefix instructions

Termination is forced at the final positive tail index. A duration of
zero mass before that index is allowed and the trace identity holds on
every independent assignment, not just on the given unitary family.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

namespace Block
open StopTail Qubit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (b : Block E) (u : b.Controls) (p : ℕ → ℝ)

def transmit (p : ℕ → ℝ) (i : ℕ) := √(p (i+1) / p i)
def reflect (p : ℕ → ℝ) (i : ℕ) := √(1 - p (i+1) / p i)

def live : ℕ → b.StateMap
  | 0 => fun _ => start
  | i+1 => fun X => Qubit.filter (keep (transmit p i)) (b.interval u (live i) i X)

def sent (i : ℕ) := b.interval u (b.live u p i) i

def emit (t i : ℕ) (X : Data b.space) : Mat Bool :=
  if i < t then Qubit.filter (stop (reflect p i)) (b.sent u p i X)
  else if i = t then b.sent u p i X else 0

variable {q : ℕ → ℝ} {t i : ℕ}

theorem live_realizes (hi : i ≤ b.count) :
    Realizes (b.grid.b i) (b.live u p i) := by
  induction i with
  | zero => rw [live,b.grid.origin]; exact Realizes.initial _
  | succ i ih =>
    exact (b.interval_realizes u hi (ih (Nat.le_of_succ_le hi))).fixed (keep _)

theorem sent_realizes (hi : i < b.count) :
    Realizes (b.grid.b (i+1)) (b.sent u p i) :=
  b.interval_realizes u hi (b.live_realizes u p hi.le)

theorem emit_realizes (t : ℕ) (hi : i < b.count) :
    Realizes (b.grid.b (i+1)) (b.emit u p t i) := by
  unfold emit
  by_cases he : i < t
  · simp only [ite_eq_left he]
    exact (b.sent_realizes u p hi).fixed (stop _)
  by_cases he' : i = t
  · simp only [ite_eq_right he,ite_eq_left he']
    exact b.sent_realizes u p hi
  simp only [ite_eq_right he,ite_eq_right he']
  exact Realizes.idle _ _

theorem balance (h : StopFilter.Last b.count q t) (hi : i ≤ t) :
    transmit (tail b.count q) i ^ 2 + reflect (tail b.count q) i ^ 2 = 1 := by
  obtain ⟨hl,hh⟩ := StopFilter.ratio_mem h hi
  rw [transmit,reflect,Real.sq_sqrt hl,Real.sq_sqrt (sub_nonneg.mpr hh),add_sub_cancel]

theorem sent_trace (i : ℕ) {X : Data b.space} (hx : ∀ j, proc (b.slice j) (X j)) :
    (b.sent u p i X).trace = (b.live u p i X).trace := b.interval_trace u _ _ hx

theorem early_trace (h : StopFilter.Last b.count q t) (hi : i < t)
    {X : Data b.space} (hx : ∀ j, proc (b.slice j) (X j)) :
    (b.emit u (tail b.count q) t i X).trace =
      (b.live u (tail b.count q) i X).trace - (b.live u (tail b.count q) (i+1) X).trace := by
  rw [emit,ite_eq_left hi,eq_sub_iff_add_eq]
  exact (filter_balance (b.balance h hi.le) (b.sent u (tail b.count q) i X)).trans
    (b.sent_trace u _ _ hx)

theorem emit_normalized (h : StopFilter.Last b.count q t)
    {X : Data b.space} (hx : ∀ j, proc (b.slice j) (X j)) :
    ∑ i : Fin b.count, (b.emit u (tail b.count q) t i X).trace = 1 := by
  let p := tail b.count q
  have he : (∑ i ∈ range t, (b.emit u p t i X).trace) =
      (b.live u p 0 X).trace - (b.live u p t X).trace := by
    rw [← sum_range_sub' (fun i => (b.live u p i X).trace) t]
    exact sum_congr rfl fun i hi => b.early_trace u h (mem_range.mp hi) hx
  rw [Fin.sum_univ_eq_sum_range (fun i => (b.emit u p t i X).trace)]
  rw [← sum_subset (range_mono h.lt) (fun i hi hne => ?_),sum_range_succ,he]
  · rw [emit,ite_eq_right (lt_irrefl _),ite_eq_left rfl,b.sent_trace u p _ hx,
      sub_add_cancel,live,start_trace]
  · have hti : t < i := le_of_not_gt fun hh => hne (mem_range.mpr hh)
    simp only [emit,ite_eq_right hti.not_gt,ite_eq_right hti.ne',trace_zero]

/-- A concrete qubit output for each allowed duration, simultaneously
realized by the controlled sequence and by CP maps on the prefix. -/
theorem filters (h : StopFilter.Last b.count q t) :
    ∃ C : ∀ i, Operation (b.rows i) Bool, Prefix b.grid b.slice C ∧
      ∀ i x, b.output C i x =
        b.emit u (tail b.count q) t i (fun j => StopHull.Unitary.matrix ((b.gates j).U x)) := by
  let p := tail b.count q
  choose C hc using fun i : Fin b.count => b.emit_realizes u p t i.isLt
  refine ⟨C,?_,fun i x => hc i _⟩
  intro X hx
  refine (sum_congr rfl fun i _ => ?_).trans (b.emit_normalized u h hx)
  exact congrArg Matrix.trace (hc i X)

#print axioms live_realizes
#print axioms emit_realizes
#print axioms balance
#print axioms early_trace
#print axioms emit_normalized
#print axioms filters

end Block
end QuantumLearning.StopBridge
