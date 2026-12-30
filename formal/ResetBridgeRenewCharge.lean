import ResetBridgeRenewCoarsen
open Finset
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.GatePair QuantumLearning.StopBridge.Declared

variable {Ω : Type} [Fintype Ω] {depth : Ω → ℕ} {m k b n : ℕ}
  {L : Set (List ℕ)} {γ : Angle}

theorem history (hs : Schedules m L) {p : Ω → ℝ} (hp : ∀ z, 0 ≤ p z)
    (ht : ∑ z, p z = 1) (hl : ∀ z, (after L (depth z)).Nonempty) :
    gain p depth m ^ 2 + ∑ z, p z * atEnd m L (depth z) ≤ F m L := by
  have hd := fun i => (permitted hs (hl i)).1
  have hm := fun i => (permitted hs (hl i)).2.1
  have ha : available m L := by
    obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
    exact active hs ((hd i).trans_le (hm i))
  have hb := (bellman ha).2 _ (coarsen_choice hp ht hd hm hl)
  rwa [objective,coarsen_gain p hd hm,coarsen_sum p hd hm (atEnd m L)] at hb

def price (m b : ℕ) (L : Set (List ℕ)) := (m:ℝ) + F m L / b

lemma price_nonneg (m b : ℕ) (L : Set (List ℕ)) : 0 ≤ price m b L :=
  add_nonneg (Nat.cast_nonneg _) (div_nonneg (F_nonneg m L) (Nat.cast_nonneg _))

def debit (m b : ℕ) (L : Set (List ℕ)) (n : ℕ) :=
  price m b L - price (m-n) b (after L n)

lemma debit_formula (hn : n ≤ m) (b : ℕ) (L : Set (List ℕ)) :
    debit m b L n = n + (F m L - atEnd m L n)/b := by
  unfold debit price atEnd
  rw [Nat.cast_sub hn]
  ring

theorem charge (hs : Schedules m L) {p : Ω → ℝ} (hp : ∀ z, 0 ≤ p z)
    (ht : ∑ z, p z = 1) (hl : ∀ z, (after L (depth z)).Nonempty) (b : ℕ) :
    mean p depth + gain p depth m ^ 2 / b ≤ ∑ i, p i * debit m b L (depth i) := by
  have hd := history hs hp ht hl
  have he (i : Ω) := debit_formula (permitted hs (hl i)).2.1 b L
  simp only [he,mul_add,← mul_div_assoc,mul_sub,sum_add_distrib,← sum_div,
    sum_sub_distrib,← Finset.sum_mul,ht,one_mul]
  exact add_le_add_right (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr hd)
    (Nat.cast_nonneg _)) _

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.history
#print axioms QuantumLearning.Reset.Renewal.charge
