import WordDistanceTree

/-!
# Conditional choices keep the full record
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


open Receiver.Decision

inductive Run (W : Record → Prop) : ℕ → Record → Prop
  | start : Run W 0 Record.empty
  | step {n : ℕ} (d : Record) (g : d.alphabet → Record) (hd : W d)
    (hg : ∀ a, Run W n (g a)) : Run W (n+1) (d.follow g)

variable {W : Record → Prop} {n : ℕ} {d : Record}

theorem Run.valid (h : Run W n d) (hw : ∀ d, W d → d.valid) : d.valid := by
  induction h with
  | start => exact Record.valid_empty
  | step d g hd _ ih => exact Record.follow_valid (hw d hd) ih

theorem repeated (hd : W d) (n : ℕ) : Run W n (d.copies n) := by
  induction n with
  | zero => exact Run.start
  | succ n ih => exact Run.step _ _ hd (fun _ => ih)

theorem Record.copies_h (hd : d.valid) (n : ℕ) : (d.copies n).h = 1 - (1-d.h)^n := by
  induction n with
  | zero => rw [Record.copies,Record.empty_h,pow_zero,sub_self]
  | succ n ih =>
    rw [Record.copies,Record.follow_h hd]
    simp only [ih,← Finset.sum_mul]
    change d.h + affinity d.p d.q * (1-(1-d.h)^n) = _
    rw [show affinity d.p d.q = 1-d.h by rw [Record.h,distSq,sub_sub_cancel],pow_succ]
    ring

theorem Run.bound (h : Run W n d) (hw : ∀ d, W d → d.valid) :
    d.h ≤ 1 - (1-best W)^n := by
  obtain ⟨hr,hb⟩ := best_spec hw
  induction h with
  | start => rw [Record.empty_h,pow_zero,sub_self]
  | @step n d g hd _ ih =>
    rw [Record.follow_h (hw _ hd)]
    refine (add_le_add_right (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (ih a) (by positivity)) _).trans ?_
    rw [← Finset.sum_mul]
    change d.h + affinity d.p d.q * (1-(1-best W)^n) ≤ _
    rw [show affinity d.p d.q = 1-d.h by rw [Record.h,distSq,sub_sub_cancel],pow_succ]
    have hh := mul_le_mul_of_nonneg_left (hb d hd) (pow_nonneg (sub_nonneg.mpr hr.2) n)
    linarith only [hh]

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.Run.valid
#print axioms QuantumLearning.WordDistance.repeated
#print axioms QuantumLearning.WordDistance.Record.copies_h
#print axioms QuantumLearning.WordDistance.Run.bound

