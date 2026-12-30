import ReceiverAccount

/-!
# The information left after any protected prefix
-/

noncomputable section
namespace QuantumLearning.Receiver

def funds (v : List ℕ) (M : ℕ) (q : ℝ) (past future : List ℕ) :=
  if past = [] then q else if future = [] then 0 else (M:ℝ) - credit v past.length

variable {ds v a b c : List ℕ} {M : ℕ} {q : ℝ}

theorem Endpoints.split (he : Endpoints ds v M)
    (hd : ds = a ++ b) (ha : a ≠ []) (hb : b ≠ []) :
    PriceBound a (credit v a.length) ∧
    PriceBound b ((M:ℝ) - credit v a.length) ∧ credit v a.length ≤ M := by
  have hh := he a.length (List.length_pos_iff.mpr ha) (by
    rw [hd,List.length_append]; exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hb))
  rw [EndBounds,hd,List.take_left,List.drop_left] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.1⟩

theorem Endpoints.funds_nonneg (he : Endpoints ds v M) (hq : (M:ℝ) ≤ q)
    (hd : ds = a ++ b) : 0 ≤ funds v M q a b := by
  by_cases ha : a = []
  · rw [funds,ite_eq_left ha]
    exact (Nat.cast_nonneg _).trans hq
  rw [funds,ite_eq_right ha]
  split
  · exact le_rfl
  next hb => exact sub_nonneg.mpr (Nat.cast_le.mpr (he.split hd ha hb).2.2)

theorem Endpoints.step (he : Endpoints ds v M) (hq : (M:ℝ) ≤ q)
    (hd : ds = a ++ b ++ c) (hb : b ≠ []) (full : b = ds → PriceBound ds q) :
    PriceBound b (funds v M q a (b ++ c) - funds v M q (a ++ b) c) := by
  by_cases ha : a = []
  · subst a
    simp only [List.nil_append] at hd
    by_cases hc : c = []
    · subst c
      rw [List.append_nil] at hd
      subst b
      simpa [funds,hb] using full rfl
    · apply PriceBound.mono (he.split hd hb hc).1
      simp only [List.nil_append,funds,ite_true,ite_eq_right hb,ite_eq_right hc]
      linarith
  · have hab : a ++ b ≠ [] := by simp [ha]
    have hb' : b ++ c ≠ [] := by simp [hb]
    rw [funds,ite_eq_right ha,ite_eq_right hb',funds,ite_eq_right hab]
    by_cases hc : c = []
    · subst c
      rw [List.append_nil] at hd
      rw [ite_eq_left rfl,sub_zero]
      exact (he.split hd ha hb).2.1
    · rw [ite_eq_right hc,List.length_append]
      apply PriceBound.mono (he.interior hd ha hc)
      linarith

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Endpoints.split
#print axioms QuantumLearning.Receiver.Endpoints.funds_nonneg
#print axioms QuantumLearning.Receiver.Endpoints.step

