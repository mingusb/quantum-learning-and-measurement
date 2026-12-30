import ReceiverSkyGridReceiver

/-!
# Smallest uniform error that can erase a complex filter
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

section
variable {m : ℕ}

def probe (w f : Fin m → ℂ) := ∑ j, w j * f j
def budget (w : Fin m → ℂ) : ℝ := ∑ j, ‖w j‖
def canErase (w f : Fin m → ℂ) (r : ℝ) :=
  ∃ u : Fin m → ℂ, (∀ j, ‖u j‖ ≤ r) ∧ probe w (f + u) = 0

def orient (z : ℂ) := (‖z‖ : ℂ)/z

theorem orient_norm (z : ℂ) : ‖orient z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [orient,h]
  · rw [orient,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      div_self (norm_ne_zero_iff.mpr h)]

theorem orient_cancel (z : ℂ) : z * orient z = ‖z‖ := by
  by_cases h : z = 0
  · simp [h]
  · exact mul_div_cancel₀ _ h

theorem probe_add (w f u : Fin m → ℂ) :
    probe w (f+u) = probe w f + probe w u := by
  simp [probe,mul_add,Finset.sum_add_distrib]

theorem nonzero_budget {w f : Fin m → ℂ} (h : probe w f ≠ 0) : 0 < budget w := by
  have a : ∃ i, w i ≠ 0 := by
    by_contra! hn
    exact h (by simp [probe,hn])
  obtain ⟨i,hi⟩ := a
  exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨i,Finset.mem_univ _,norm_pos_iff.mpr hi⟩

/-- The infimum is attained. All the slots can cooperate to erase the
response, including slots whose target amplitude vanishes. -/
theorem exact_uniform_error (w f : Fin m → ℂ) (hw : 0 < budget w) (r : ℝ) :
    canErase w f r ↔ ‖probe w f‖ / budget w ≤ r := by
  constructor
  · rintro ⟨u,hu,he⟩
    rw [probe_add] at he
    have hz := eq_neg_of_add_eq_zero_left he
    rw [hz,norm_neg,div_le_iff₀ hw,mul_comm,budget,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)
  · intro hr
    let a := -probe w f / (budget w : ℂ)
    have ha : ‖a‖ ≤ r := by
      unfold a
      rwa [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw]
    refine ⟨fun i => a * orient (w i), ?_, ?_⟩
    · intro i
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (orient_norm _)).trans ha
    · rw [probe_add]
      have hh : probe w (fun i => a * orient (w i)) = a * (budget w : ℂ) := by
        simp only [probe,budget,Complex.ofReal_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_left_comm,orient_cancel]
      rw [hh,show a = -probe w f / (budget w : ℂ) by rfl,div_mul_cancel₀ _ (by exact_mod_cast hw.ne'),add_neg_cancel]
end

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.orient_norm
#print axioms QuantumLearning.Receiver.Decision.Sky.orient_cancel
#print axioms QuantumLearning.Receiver.Decision.Sky.probe_add
#print axioms QuantumLearning.Receiver.Decision.Sky.nonzero_budget
#print axioms QuantumLearning.Receiver.Decision.Sky.exact_uniform_error
