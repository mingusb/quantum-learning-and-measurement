import RetryMatched
import PaperAuditPooledNormalization

/-! # What can a better sequential circuit gain at the same budget?

The upper endpoint follows from normalization. At the lower endpoint
one needs the pooled converse, which also permits fault information.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

open scoped Kronecker


open Pooled
variable {J : Type} [Fintype J] {n q : ℕ} {p : Law n}

theorem pass_normalized (h : Run q p) (m : ℕ) :
    within p m ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨nonnegative (from_lab h) m,?_⟩
  refine le_trans ?_ (probabilities h).2.2.le
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ => ?_
  dsimp
  split
  · simp
  · simpa using (probabilities h).1 j x

theorem sequential_interval (F : Substitution n J) (hn : n = 1000000) :
    ∃ r : Law n, Run 2010000 r ∧ implements F (readList admissible242 n 10000) r ∧
      49999/50000 < within r 100 ∧
      (∀ q p, Run (n:=n) q p → q ≤ 2010000 → within p 100 - within r 100 < 1/50000) ∧
      (∀ q p, Run (n:=n) q p → q ≤ 2001000 → 98664/100000 < within r 100 - within p 100) := by
  obtain ⟨r,hr,he,hs⟩ := million_witness F hn
  rw [show 2*n+10000 = 2010000 by omega] at hr
  refine ⟨r,hr,he,hs,?_,?_⟩
  · intro a v hv _
    linarith [(pass_normalized hv 100).2]
  · intro a v hv ha
    have h := (Pooled.finite (from_lab hv) hn.ge).2 (by omega)
    linarith only [h,hs]

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.pass_normalized
#print axioms QuantumLearning.GateTetra.Retry.sequential_interval
