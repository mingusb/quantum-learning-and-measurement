import StopBridgeRunError
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

namespace Timing

variable {α u v a b : ℝ} {k g s j : ℕ} {ls : List ℕ}

def squares (ls : List ℕ) : ℝ :=
  (ls.map fun j : ℕ => ((j:ℝ)+1)^2).sum

theorem walk_independent (hu : 0 ≤ u) (ls : List ℕ) :
    walk 0 u ls ^ 2 = u^2 + squares ls := by
  induction ls using List.reverseRecOn with
  | nil => simp [squares]
  | append_singleton ls j ih =>
    rw [walk_last,stretch_sq le_rfl (walk_nonneg _ hu _) (by positivity),ih]
    simp [squares,add_assoc]

theorem independent (hp : 0 < p) (hl : ls ≠ []) :
    precision p (cuts p 0 ls) = p * squares ls := by
  rw [mapped hp (Nat.zero_le _) hl,show ratio p 0 = 0 by simp [ratio],
    walk_independent le_rfl]
  simp

theorem packed_independent (hp : 0 < p) (g s : ℕ) :
    precision p (List.replicate g p ++ List.replicate s 0) =
      p * (((g:ℝ)+1)^2 + s) := by
  rw [← packed_cuts,independent hp (by simp)]
  simp [squares,List.map_replicate,List.sum_replicate]

#print axioms walk_independent
#print axioms independent
#print axioms packed_independent
end Timing
end Phase.MemorySchedule
