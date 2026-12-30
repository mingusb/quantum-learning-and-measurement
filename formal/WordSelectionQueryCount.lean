import WordSelectionBaseProgram

/-!
# The query trace for the information search and the common numerical budget
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {Ω : Type}

inductive Trace (ask : Query Ω) : ℕ → ℝ × Ω → List ℝ → ℝ × Ω → Prop where
  | finish (v : ℝ × Ω) : Trace ask 0 v [] v
  | more (s : ℕ) (v : ℝ × Ω) (qs : List ℝ) (w : ℝ × Ω)
      (next : Trace ask s (refineWord ask s v) qs w) :
      Trace ask (s+1) v (stretch s * v.1 :: qs) w

theorem schedule_calls (ask : Query Ω) (s : ℕ) (v : ℝ × Ω) :
    ∃ qs, Trace ask s v qs (search ask s v) ∧ qs.length = s := by
  induction s generalizing v with
  | zero => exact ⟨[],.finish v,rfl⟩
  | succ s ih =>
    obtain ⟨qs,ht,hc⟩ := ih (refineWord ask s v)
    exact ⟨_,.more _ _ _ _ ht,by simp [hc]⟩

lemma rounds_le (m : ℕ) : rounds m ≤ steps m := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  refine le_trans ?_ (Nat.le_pow_clog (by decide : 1 < 2) (512 * Nat.clog 2 (2+6*m)))
  apply Nat.mul_le_mul (by decide)
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  exact (by omega : 1+6*m ≤ 2+6*m).trans (Nat.le_pow_clog (by decide) _)

theorem call_numbers (m : ℕ) : 32 * (rounds m + 1) ≤ 32 * (steps m + 1) ∧
    499 / 50 * (513/512 : ℝ) < 10 ∧ 63 / 64 ≤ (128/129:ℝ) * (199/200) := by
  have h := rounds_le m
  exact ⟨by omega,by norm_num,by norm_num⟩

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.schedule_calls
#print axioms QuantumLearning.WordSelection.rounds_le
#print axioms QuantumLearning.WordSelection.call_numbers

