import ReceiverVectors
import ReceiverDesign

/-!
# Physical realization of each corrected panel
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

def scaledCost (H : ℕ) := 9801*H^2
def Entry.adjusted (H : ℕ) (e : Entry) := scaledCost H + 199*e.effort
def Entry.suitable (H : ℕ) (e : Entry) := 0 < e.effort ∧ e.effort ≤ H^2

instance (e : Entry) (H : ℕ) : Decidable (e.suitable H) := by unfold Entry.suitable; infer_instance

def Entry.level (H : ℕ) (e : Entry) : ℝ := Real.sqrt e.effort / H

variable {H : ℕ} {e : Entry}

theorem scaledCost_pos (hh : 0 < H) : 0 < scaledCost H :=
  Nat.mul_pos (by decide) (pow_pos hh 2)

theorem Entry.level_valid (h : e.suitable H) (hh : 0 < H) :
    e.level H ∈ Set.Icc (0:ℝ) 1 := by
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr hh
  refine ⟨div_nonneg (Real.sqrt_nonneg _) hp.le, (div_le_one hp).mpr ?_⟩
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hp.le,by exact_mod_cast h.2⟩

theorem Entry.level_cost (e : Entry) (hh : 0 < H) (i : Step) :
    1 + lossRatios exposureLoss i * e.level H ^ 2 =
      (e.adjusted H : ℝ) / scaledCost H := by
  rw [exposureLoss_eq,costRatio,level,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold Entry.adjusted scaledCost
  push_cast
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr hh
  field_simp

theorem Entry.realize (h : e.suitable H) :
    ∃ z : Orientation, ∀ d, z.rate e.input d * e.level H = e.value d / H := by
  have hp : 0 < Real.sqrt e.effort := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.1)
  obtain ⟨z,hz⟩ := e.orientations hp (Real.sq_sqrt (Nat.cast_nonneg _)).symm.le
  refine ⟨z,fun d => ?_⟩
  rw [hz,level,← mul_div_assoc,div_mul_cancel₀ _ hp.ne']

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.scaledCost_pos
#print axioms QuantumLearning.Receiver.Entry.level_valid
#print axioms QuantumLearning.Receiver.Entry.level_cost
#print axioms QuantumLearning.Receiver.Entry.realize

