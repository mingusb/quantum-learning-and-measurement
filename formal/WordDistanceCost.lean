import WordDistanceSeventh

/-!
# Comparison of repetition counts at a prescribed confidence
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


variable {d e : Record} {W : Record → Prop} {n k : ℕ} {ε : ℝ}

theorem Record.copies_valid (hd : d.valid) (n : ℕ) : (d.copies n).valid := by
  induction n with
  | zero => exact Record.valid_empty
  | succ n ih => exact Record.follow_valid hd (fun _ => ih)

theorem cost (hd : d.valid) (hw : ∀ e, W e → e.valid) (hb : best W ≤ 100*d.h)
    (he : Run W n e) (hk : 7*n ≤ k) (hε : ε ≤ 1/3) (he' : e.err ≤ ε)
    (hsmall : best W ≤ 1/2 ∨ (1/2:ℝ)^k ≤ 2*ε) :
    (d.copies (139*k)).err ≤ ε := by
  have hr := (best_spec hw).1
  have hx := Record.range hd
  have ha := amplify hx hr hb
  have hu := Record.err_le (Record.copies_valid hd (139*k))
  rw [Record.copies_h hd,sub_sub_cancel,pow_mul] at hu
  have h1 := hu.trans (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hx.2) _) ha k)
  suffices max (1-best W) (1/2) ^ k ≤ 2*ε by linarith only [this,h1]
  by_cases h : 1/2 ≤ 1-best W
  · rw [max_eq_left h]
    refine (pow_le_pow_of_le_one (sub_nonneg.mpr hr.2) (sub_le_self _ hr.1) hk).trans ?_
    rw [Nat.mul_comm,pow_mul]
    have ht : (1-best W)^n ≤ 1-e.h := by linarith only [he.bound hw]
    refine (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hr.2) n) ht 7).trans ?_
    exact (Record.seventh (he.valid hw) (he'.trans hε)).trans (by linarith only [he'])
  · rw [max_eq_right (le_of_not_ge h)]
    exact hsmall.resolve_left (by linarith only [h])

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.Record.copies_valid
#print axioms QuantumLearning.WordDistance.cost

