import LearnBridgeSlotFit
import LearnBridgeProbeAccess

/-!
# A valid laboratory timeline for every separated rectangle
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
open Mesh
variable {T δ : ℝ} {n m : ℕ}

theorem sorted_strict {r : Cells n m} (hr : Function.Injective r) :
    (schedule r).Pairwise (fun i j => r i < r j) := by
  have h₁ : (inputs n).Nodup := List.nodup_ofFn.mpr Function.injective_id
  have h₂ : (schedule r).Nodup := (schedule_perm r).nodup_iff.mpr h₁
  have h₃ : (schedule r).Pairwise (· ≠ ·) := h₂
  exact ((schedule_sorted r).and h₃).imp fun h => h.1.lt_of_ne (hr.ne h.2)

def slot (P : Experiment) (hT : 0 < T) (i : Fin P.n) : Slot where
  left := ((P.whereCell i).val:ℝ) * step T P.m
  right := (((P.whereCell i).val:ℝ)+1) * step T P.m
  ordered := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (step_pos hT P.m_pos).le
  axis := P.labels i
  side := P.placement i
  envelope := P.signal i
  legal := P.legal i

def windows (P : Experiment) (hT : 0 < T) := (schedule P.whereCell).map (slot P hT)

theorem covered (P : Experiment) (hT : 0 < T) : Ready 0 T (windows P hT) := by
  have ht := step_pos hT P.m_pos
  refine ⟨hT.le, ?_, ?_⟩
  · intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) ht.le
    have hh : ((P.whereCell i).val:ℝ) + 1 ≤ P.m := by exact_mod_cast (P.whereCell i).isLt
    refine (mul_le_mul_of_nonneg_right hh ht.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by exact_mod_cast P.m_pos.ne')
  rw [windows, List.pairwise_map]
  refine (sorted_strict P.separate).imp fun {i j} hij => ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij :
    ((P.whereCell i).val:ℝ) + 1 ≤ (P.whereCell j).val) ht.le

#print axioms sorted_strict
#print axioms covered

end QuantumLearning.Control.Spin
