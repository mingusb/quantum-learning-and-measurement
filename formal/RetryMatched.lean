import RetryChannel

/-! # The three probabilities for the same nominal list and failed calls

The same first and second substitute channel enters the general tester
and the unflagged sequential circuit. The third substitute channel is
unrestricted. The converse is the existing pooled bound, including flags.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

open scoped Kronecker

open scoped MatrixOrder ComplexOrder
open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.Reset.Ports QuantumLearning.PaperAudit.Rotations QuantumLearning.PaperAudit.Quota

lemma noise_allowance (j : Label) : (fun _ : Label => noise) j ∈ Set.Icc (0:ℝ) 0.000005 := by
  constructor <;> norm_num [noise]

lemma tester_block (F : FailedCalls) (m : ℕ) :
    admissibleOn single (built effect : Panel (10000*m)) ∧
    1 - pass (pair F) (built effect : Panel (10000*m)) m ≤ (0.246:ℝ)^m/10 := by
  have h := circuit_rates m (F.ch 0) (F.ch 1) (F.channel 0) (F.channel 1)
    (fun _ => noise) (fun _ => noise) noise_allowance noise_allowance
  exact ⟨h.1,h.2.1⟩

lemma tester_num (F : FailedCalls) (m : ℕ) (b : ℝ) (hb : (0.246:ℝ)^m/10 < b) :
    admissibleOn single (built effect : Panel (10000*m)) ∧
    1 - pass (pair F) (built effect : Panel (10000*m)) m < b := by
  have h := tester_block F m
  exact ⟨h.1,h.2.trans_lt hb⟩

theorem tester_million (F : FailedCalls) :
    admissibleOn single (built effect : Panel (10000*100)) ∧
    1 - pass (pair F) (built effect : Panel (10000*100)) 100 < (2:ℝ)/10^62 :=
  tester_num F 100 _ million_discount.2

/-- All three sides use the same replacement data. The second comparison
is between sequential circuits and differs only in the hard call limit.
The successful circuit never sees the labels or the failed-call channels. -/
theorem matched_million (F : FailedCalls) (n : ℕ) (hn : n = 1000000) :
    (admissibleOn single (built effect : Panel (10000*100)) ∧
      1 - pass (pair F) (built effect : Panel (10000*100)) 100 < (2:ℝ)/10^62) ∧
    (∀ q : ℕ, ∀ p : Pooled.Law n, Pooled.Run q p → q ≤ 2000000 →
      Pooled.within p 100 < 1/12000) ∧
    Circuit.fits emptyHold (readList admissible242 n 10000) 2010000 ∧
    (∀ z, 49999/50000 < passAt (model F n) z admissible242 100 10000) ∧
    ∃ p : Pooled.Law n, Pooled.Run 2010000 p ∧
      implements (model F n) (readList admissible242 n 10000) p ∧
      49999/50000 < Pooled.within p 100 := by
  have h := million_comparison (model F n) hn
  rw [show 2*n+10000 = 2010000 by omega] at h
  exact ⟨tester_million F,h⟩

theorem matched_limits (F : FailedCalls) (z : ∀ n, Answers n)
    (p : ∀ n, Pooled.Law n) (q : ℕ → ℕ)
    (hp : ∀ n, Pooled.Run (q n) (p n)) (hq : ∀ n, q n ≤ 2*n) :
    Filter.Tendsto (fun n => Pooled.within (p n) (n/10000)) Filter.atTop (nhds 0) ∧
    (∀ n, 1000*(2*n+extra n) ≤ 1003*(2*n)) ∧
    Filter.Tendsto (fun n => passAt (model F n) (z n) admissible186
      (n/10000) (extra n)) Filter.atTop (nhds 1) :=
  ⟨limit_zero p q hp hq,extra_cost,limit_one (model F) z⟩

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.tester_million
#print axioms QuantumLearning.GateTetra.Retry.matched_million
#print axioms QuantumLearning.GateTetra.Retry.matched_limits
