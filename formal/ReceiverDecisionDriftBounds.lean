import ReceiverDecisionDriftSum

/-!
# A fitted upper bound and a simultaneous lower bound on every fit
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


structure Guarantee (p : FitData) (xs : List Sample) (s : Stats) : Prop where
  lower : ∀ z, (s.lo:ℝ) - (eval s.moments z).re ≤ (p.u:ℝ) * cost p.m xs z
  upper : (p.d:ℝ) * cost p.m xs (trial p.b p.d) ≤ (s.hi:ℝ)
  baseLo : (s.baseLo:ℝ) ≤ base xs
  baseHi : base xs ≤ (s.baseHi:ℝ)

theorem extend {p : FitData} {a : Sample} {g : Test} {xs : List Sample} {s : Stats}
    (hd : 0 < p.d) (h : passes p a g = true) (hs : Guarantee p xs s) :
    Guarantee p (a::xs) (tally p a g s) := by
  have hw : (0:ℝ) ≤ a.w := Nat.cast_nonneg _
  constructor
  · intro z
    rw [step,cost,List.map_cons,List.sum_cons,mul_add,mul_left_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (support_bound h _) hw) (hs.lower z)
  · simp only [cost,List.map_cons,List.sum_cons,tally,Nat.cast_add,Nat.cast_mul]
    rw [mul_add,mul_left_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (fit_bound hd h) hw) hs.upper
  · simp only [base,List.map_cons,List.sum_cons,tally,Nat.cast_add,Nat.cast_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (base_bound h).1 hw) hs.baseLo
  · simp only [base,List.map_cons,List.sum_cons,tally,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    exact add_le_add (mul_le_mul_of_nonneg_left (base_bound h).2 hw) hs.baseHi

theorem run_valid {p : FitData} (hd : 0 < p.d)
    {xs : List Sample} {gs : List Test} (h : (run p xs gs).ok = true) :
    Guarantee p xs (run p xs gs) := by
  induction xs generalizing gs with
  | nil =>
    cases gs with
    | nil => constructor <;> simp [cost,base,run,empty,eval_zero]
    | cons => simp [run,empty] at h
  | cons a xs ih =>
    cases gs with
    | nil => simp [run,empty] at h
    | cons g gs =>
      rw [run] at h ⊢
      obtain ⟨ha,hs⟩ := Bool.and_eq_true _ _ |>.mp h
      exact extend hd ha (ih hs)

end QuantumLearning.Receiver.Decision.Drift

#print axioms QuantumLearning.Receiver.Decision.Drift.extend
#print axioms QuantumLearning.Receiver.Decision.Drift.run_valid

