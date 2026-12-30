import ReceiverTimed

/-!
# Realizing a weighted block of corrected control vectors
-/

noncomputable section
namespace QuantumLearning.Receiver

structure Batch where
  entries : List Entry
  power : ℕ
  cost : ℕ

def Batch.panels (u : Batch) := u.entries.map Entry.input

def Batch.good (D : ℕ) (u : Batch) : Bool :=
  decide (0 < u.entries.length) && decide (0 < u.power) &&
  u.entries.all (fun e => decide (e.effort ≤ u.power)) &&
  decide (u.power * 100^(2*u.entries.length) ≤ u.cost * D^(2*u.entries.length))

def Batch.coeff (v : ℝ) (u : Batch) := Real.sqrt u.power / v^u.panels.length

variable {u : Batch} {D : ℕ}

theorem Batch.choose (hg : u.good D = true) :
    u.panels ≠ [] ∧ 0 < Real.sqrt u.power ∧
      Settings u.panels (fun d => whole u.entries d / Real.sqrt u.power) := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hg
  obtain ⟨⟨⟨hl,hp⟩,he⟩,_⟩ := hg
  have hr : 0 < Real.sqrt u.power := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  refine ⟨List.ne_nil_of_length_pos (by rwa [panels,List.length_map]),hr,block_settings hr ?_⟩
  intro e h
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (he e h)

theorem Batch.cost_bound (hg : u.good D = true) (hd : 0 < D) :
    u.coeff (D/100)^2 ≤ (u.cost:ℝ) := by
  have h := of_decide_eq_true ((Bool.and_eq_true _ _).mp hg).2
  rw [coeff,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),panels,List.length_map,
    div_le_iff₀ (by positivity),← pow_mul,mul_comm u.entries.length,div_pow,
    ← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem Batch.cancel (hg : u.good D = true) {v : ℝ} (hv : 0 < v) (d : Direction) :
    u.coeff v * (v^u.panels.length * (whole u.entries d / Real.sqrt u.power)) =
      whole u.entries d := by
  have hp := hg
  have hs := (Batch.choose hp).2.1
  rw [coeff,← mul_assoc,div_mul_cancel₀ _ (pow_pos hv _).ne',mul_div_cancel₀ _ hs.ne']

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Batch.choose
#print axioms QuantumLearning.Receiver.Batch.cost_bound
#print axioms QuantumLearning.Receiver.Batch.cancel

