import ResetBridgeRenewBellman
open Finset
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.GatePair QuantumLearning.StopBridge.Declared

variable {Ω : Type} [Fintype Ω] {depth : Ω → ℕ} {m k b n : ℕ}
  {L : Set (List ℕ)} {γ : Angle}

theorem scale (γ : Angle) (m : ℕ) (L : Set (List ℕ)) :
    (design γ m L).info = γ.θ^2 * F m L := by
  induction m using Nat.strong_induction_on generalizing L with
  | ind m ih =>
    by_cases ha : available m L
    · have he (q : Fin m → ℝ) : result γ L q = γ.θ^2 * objective L q := by
        rw [result,objective,mul_pow,mul_add,Finset.mul_sum]
        refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
        have hi : m - duration i < m := Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) (Nat.succ_pos _)
        rw [ih _ hi,atEnd]
        ring
      obtain ⟨p,hp,ht⟩ := (best γ ha).1
      obtain ⟨q,hq,hu⟩ := (bellman ha).1
      apply le_antisymm
      · rw [ht,he]
        exact mul_le_mul_of_nonneg_left ((bellman ha).2 p hp) (sq_nonneg _)
      · rw [hu,← he]
        exact (best γ ha).2 q hq
    · have hf (a : Angle) : design a m L = .done := by rw [design,dite_eq_right ha]
      rw [F,hf,hf,Tree.info,mul_zero]

lemma duration_pos (i : Fin m) : 0 < duration i := Nat.succ_pos _
lemma duration_le (i : Fin m) : duration i ≤ m := i.isLt

lemma gain_one {q : Fin m → ℝ} (hq : Choice L q) (hm : 0 < m) : 1 ≤ gain q duration m := by
  have hq' : survival q duration 0 = 1 := by
    simp only [survival,ite_eq_left (duration_pos _),hq.2.1]
  have hi := single_le_sum (f := fun n => √(survival q duration n))
    (fun _ _ => Real.sqrt_nonneg _) (mem_range.mpr hm)
  rw [hq',Real.sqrt_one] at hi
  exact hi

theorem F_one (hl : Schedules m L) (hm : 0 < m) : 1 ≤ F m L := by
  obtain ⟨q,hq,he⟩ := (bellman (active hl hm)).1
  rw [he,objective]
  exact (one_le_pow₀ (gain_one hq hm)).trans (le_add_of_nonneg_right
    (sum_nonneg fun i _ => mul_nonneg (hq.1 i) (F_nonneg _ _)))

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.scale
#print axioms QuantumLearning.Reset.Renewal.gain_one
#print axioms QuantumLearning.Reset.Renewal.F_one
