import ReceiverStabilityGroups

/-!
# Transmission ratios and the panels outside a given block
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

def limit : ℝ := 991/990
def penalty : ℝ := limit^167

theorem limit_ge : 1 ≤ limit := by norm_num [limit]

theorem penalty_pos : 0 < penalty := pow_pos (zero_lt_one.trans_le limit_ge) _

theorem base_pos (n : ℕ) : 0 < visibility n := pow_pos (by norm_num) _

theorem transmission_pos (h : permitted ε ps) : 0 < transmission ps := by
  apply List.prod_pos
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  exact (h p hp).2.2.2.1

theorem ratio_pos (h : permitted ε ps) : 0 < ratio ps :=
  div_pos (transmission_pos h) (base_pos _)

theorem ratio_append (a b : List Sample) :
    ratio (a++b) = ratio a * ratio b := by
  simp only [ratio,transmission,List.map_append,List.prod_append,List.length_append,
    visibility,pow_add,div_mul_div_comm]

theorem transmit (ps : List Sample) : transmission ps = ratio ps * visibility ps.length :=
  (div_mul_cancel₀ _ (base_pos _).ne').symm

theorem ratio_ceiling (h : permitted ε ps) : ratio ps ≤ limit^ps.length := by
  rw [ratio,div_le_iff₀ (base_pos _),visibility,← mul_pow,
    show limit*(99/100) = 991/1000 by norm_num [limit]]
  induction ps with
  | nil => simp [transmission]
  | cons p ps ih =>
    have ht := permitted_tail h
    rw [List.length_cons,pow_succ']
    exact mul_le_mul (h p List.mem_cons_self).2.2.2.2 (ih ht)
      (transmission_pos ht).le (by norm_num)

theorem outside (h : permitted ε gs.flatten) (hp : ps ∈ gs) :
    ∃ xs, permitted ε xs ∧ xs.length + ps.length = gs.flatten.length ∧
      ratio gs.flatten = ratio xs * ratio ps := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hp
  simp only [List.flatten_append,List.flatten_cons] at h ⊢
  refine ⟨a.flatten ++ b.flatten,?_,?_,?_⟩
  · intro p ht
    exact h p (by
      rcases List.mem_append.mp ht with hf|hf
      · exact List.mem_append_left _ hf
      · exact List.mem_append_right _ (List.mem_append_right _ hf))
  · simp only [List.length_append]; omega
  · simp only [ratio_append]
    ring

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.limit_ge
#print axioms QuantumLearning.Receiver.Robust.penalty_pos
#print axioms QuantumLearning.Receiver.Robust.base_pos
#print axioms QuantumLearning.Receiver.Robust.transmission_pos
#print axioms QuantumLearning.Receiver.Robust.ratio_pos
#print axioms QuantumLearning.Receiver.Robust.ratio_append
#print axioms QuantumLearning.Receiver.Robust.transmit
#print axioms QuantumLearning.Receiver.Robust.ratio_ceiling
#print axioms QuantumLearning.Receiver.Robust.outside

