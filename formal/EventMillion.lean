import EventPass

/-! # The best probability of at most a hundred mistakes on a million devices

Both optima use the same class of circuits and include the same events.
The quotient is defined even in a class whose supremum is not attained,
since announcing a fixed list passes with strictly positive probability.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Pooled
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000
variable {n : ℕ} {J : Type} [Fintype J] {F : Substitution n J} {L : Labs n}

theorem Tests.positive (h : Tests F L) (b m : ℕ) : 0 < bestPass L b m := by
  obtain ⟨p,hp,he⟩ := h.free
  refine lt_of_lt_of_le ?_ (h.le_best m (Nat.zero_le b) hp)
  rw [within_eq]
  apply Finset.sum_pos'
  · intro z _
    rw [he,Circuit.val,seed_one,one_mul]
    apply mul_nonneg (by positivity)
    unfold scoreAt
    split <;> norm_num
  · let g : Answers n := fun _ => 0
    refine ⟨g,Finset.mem_univ _,?_⟩
    rw [he,Circuit.val,seed_one,one_mul]
    have hh : scoreAt m g g = 1 := by simp [scoreAt,errors]
    change 0 < (1/4:ℝ)^n * scoreAt m g g
    rw [hh,mul_one]
    positivity

theorem Tests.low (h : Tests F L) (hn : n = 1000000) :
    bestPass L 2000000 100 ≤ (0.9101:ℝ)^100 := by
  apply h.best_le
  intro q hq p hp
  have hb := accuracy hp (by omega)
  rwa [show n/10000 = 100 by omega] at hb

theorem Tests.middle (h : Tests F L) (hn : n = 1000000) :
    bestPass L 2001000 100 ≤ 1/75 := by
  apply h.best_le
  intro q hq p hp
  exact ((Pooled.finite (from_lab hp) hn.ge).2 (by omega)).le

theorem Tests.high (h : Tests F L) (hn : n = 1000000) :
    49999/50000 < bestPass L 2010000 100 := by
  obtain ⟨p,hp,he⟩ := h.reads
  refine lt_of_lt_of_le ?_ (h.le_best 100 (by omega) hp)
  rw [within_eq,← prior_total n (49999/50000)]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro z _
  rw [he]
  exact mul_lt_mul_of_pos_left (million_program F z hn) (pow_pos (by norm_num) _)

private lemma round_low : (0.9101:ℝ)^100 < 810796/10000000000 := by norm_num

/-- All figures describe the probability of passing the list as a whole.
Increasing a budget by 0.5 percent multiplies the optimal probability
by more than 12,333 and reduces the optimal failure probability by a
factor greater than 49,995 when the latter quotient is defined. -/
theorem Tests.million (h : Tests F L) (hn : n = 1000000) :
    0 < bestPass L 2000000 100 ∧
    bestPass L 2000000 100 < 1/10000 ∧
    49999/50000 < bestPass L 2010000 100 ∧
    12333 < bestPass L 2010000 100 / bestPass L 2000000 100 ∧
    9998989/10000000 < bestPass L 2010000 100 - bestPass L 2000000 100 ∧
    98664/100000 < bestPass L 2010000 100 - bestPass L 2001000 100 ∧
    49995*(1-bestPass L 2010000 100) < 1-bestPass L 2000000 100 := by
  have hp := h.positive 2000000 100
  have hl := lt_of_le_of_lt (h.low hn) round_low
  have hm := h.middle hn
  have hu := h.high hn
  refine ⟨hp,by linarith only [hl],hu,(lt_div_iff₀ hp).2 ?_,?_,?_,?_⟩
  all_goals linarith only [hl,hm,hu]

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.Tests.positive
#print axioms QuantumLearning.GateTetra.Retry.Tests.low
#print axioms QuantumLearning.GateTetra.Retry.Tests.middle
#print axioms QuantumLearning.GateTetra.Retry.Tests.high
#print axioms QuantumLearning.GateTetra.Retry.Tests.million
