import ReceiverPanel

/-!
# Exact product cost of an arbitrarily scaled list of controls
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

def totalCost (H : ℕ) (es : List Entry) := (es.map (Entry.adjusted H)).prod

def levels (H : ℕ) (A : Step → Entry) (i : Step) := (A i).level H

theorem product_cost (A : Step → Entry) {H : ℕ} (hh : 0 < H) :
    normalizer (lossRatios exposureLoss) (levels H A) ^ 2 =
      (totalCost H (List.ofFn A) : ℝ) / (scaledCost H : ℝ)^200 := by
  rw [normalizer_sq (fun i => (exposureLoss_eq i).symm ▸ costRatio_pos)]
  simp_rw [levels,Entry.level_cost _ hh]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    show Fintype.card Step = 200 from Fintype.card_fin _,totalCost,List.map_ofFn,
    List.prod_ofFn,Nat.cast_prod]
  rfl

def reads (z : Step → Orientation) (A : Step → Entry) (d : Direction) (i : Step) :=
  (z i).rate (A i).input d

theorem reads_eq {A : Step → Entry} {H : ℕ} (h : ∀ i, (A i).suitable H) :
    ∃ z : Step → Orientation, ∀ d,
      signal (reads z A d) (levels H A) = whole (List.ofFn A) d / H := by
  choose z hz using fun i => Entry.realize (h i)
  refine ⟨z,fun d => ?_⟩
  rw [whole_eq,List.map_ofFn,List.sum_ofFn,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => hz i d

theorem cost_pos (es : List Entry) {H : ℕ} (hh : 0 < H) : 0 < totalCost H es := by
  induction es with
  | nil => exact Nat.one_pos
  | cons e es ih =>
    rw [totalCost,List.map_cons,List.prod_cons]
    exact Nat.mul_pos ((scaledCost_pos hh).trans_le (Nat.le_add_right _ _)) ih

theorem as_family {es : List Entry} (he : es.length = 200) :
    ∃ A : Step → Entry, List.ofFn A = es := by
  have h (u : List Entry) (n : ℕ) (hn : u.length = n) :
      ∃ A : Fin n → Entry, List.ofFn A = u := by
    subst n
    exact ⟨u.get,List.ofFn_get u⟩
  exact h es 200 he

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.product_cost
#print axioms QuantumLearning.Receiver.reads_eq
#print axioms QuantumLearning.Receiver.cost_pos
#print axioms QuantumLearning.Receiver.as_family

