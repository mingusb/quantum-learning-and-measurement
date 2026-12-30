import PaperAuditPooledExponential

/-!
# Two million freely allocated calls, or even a thousand more
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {n q m : ℕ} {p : Law n}

theorem shared (h : Tree n q (start n) p) (hbudget : q ≤ 2*n)
    (hm : 10000*m ≤ n) : within p m ≤ (0.9101:ℝ)^m := by
  simpa using grouped h (r:=0) hbudget hm

lemma extra (h : Tree n q (start n) p) (hbudget : q ≤ 2*n+10*m)
    (hm : 10000*m ≤ n) : within p m ≤ (0.9575:ℝ)^m := by
  apply le_of_mul_le_mul_left _ (pow_pos clean_price.1 (10*m))
  apply le_trans (grouped h hbudget hm)
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num [discount]) _

lemma more (h : Tree n q (start n) p) (hbudget : q ≤ 2*n+18*m)
    (hm : 10000*m ≤ n) : within p m ≤ (0.997:ℝ)^m := by
  apply le_of_mul_le_mul_left _ (pow_pos clean_price.1 (18*m))
  apply le_trans (grouped h hbudget hm)
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num [discount]) _

lemma finite (h : Tree n q (start n) p) (hn : 1000000 ≤ n) :
    (q ≤ 2*n → within p 100 < 1/12000) ∧
    (q ≤ 2*n+1000 → within p 100 < 1/75) := by
  exact ⟨fun hq => (shared h hq hn).trans_lt (by norm_num),
    fun hq => (extra h hq hn).trans_lt (by norm_num)⟩

theorem million_devices {p : Law 1000000} (h : Tree 1000000 q (start 1000000) p) :
    (q ≤ 2000000 → within p 100 < 1/12000) ∧
    (q ≤ 2001000 → within p 100 < 1/75) :=
  finite h le_rfl

#print axioms shared
#print axioms extra
#print axioms more
#print axioms million_devices
end QuantumLearning.GateTetra.Pooled
