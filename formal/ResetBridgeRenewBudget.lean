import ResetBridgeRenewScale
open Finset
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.GatePair QuantumLearning.StopBridge.Declared

variable {Ω : Type} [Fintype Ω] {depth : Ω → ℕ} {m k b n : ℕ}
  {L : Set (List ℕ)} {γ : Angle}

lemma mean_eq (p : Ω → ℝ) (hl : ∀ i, depth i ≤ m) :
    ∑ j ∈ range m, survival p depth j = mean p depth := by
  unfold survival mean
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,show (range m).filter (fun j => j < depth i) = range (depth i) from ?_]
  · simp [mul_comm]
  · ext j
    simp only [mem_filter,mem_range]
    have := hl i
    omega

lemma gain_sq {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hl : ∀ i, depth i ≤ m) :
    gain p depth m ^ 2 ≤ m * mean p depth := by
  have h := StopBridge.Dyadic.sq_sum m (fun j => √(survival p depth j))
  simp only [Real.sq_sqrt (survival_nonneg hp depth _),mean_eq p hl] at h
  exact h

theorem F_bound (m : ℕ) (L : Set (List ℕ)) : F m L ≤ (m:ℝ)^2 := by
  induction m using Nat.strong_induction_on generalizing L with
  | ind m ih =>
    by_cases ha : available m L
    · obtain ⟨q,hq,he⟩ := (bellman ha).1
      rw [he,objective]
      refine (add_le_add_left (gain_sq hq.1 duration_le) _).trans ?_
      rw [mean,Finset.mul_sum,← sum_add_distrib]
      calc
        _ ≤ ∑ i, q i * (m:ℝ)^2 := by
          refine sum_le_sum fun i _ => ?_
          have hi := duration_le i
          have hpos := duration_pos i
          have hb := ih (m-duration i) (by omega) (after L (duration i))
          rw [Nat.cast_sub hi] at hb
          have hk : (m:ℝ) * duration i + atEnd m L (duration i) ≤ (m:ℝ)^2 := by
            unfold atEnd
            nlinarith only [hb,mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr hi : (duration i:ℝ) ≤ m) (Nat.cast_nonneg (duration i))]
          rw [mul_left_comm (m:ℝ),← mul_add]
          exact mul_le_mul_of_nonneg_left hk (hq.1 i)
        _ = _ := by rw [← Finset.sum_mul,hq.2.1,one_mul]
    · rw [F,design,dite_eq_right ha,Tree.info]
      exact sq_nonneg _

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.mean_eq
#print axioms QuantumLearning.Reset.Renewal.gain_sq
#print axioms QuantumLearning.Reset.Renewal.F_bound
