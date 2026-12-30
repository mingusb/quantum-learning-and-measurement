import StopBridgeUniformOrder
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

variable {f : ℕ → ℕ}

def width (L : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  ((range L).filter (fun j => i < f j)).card

lemma width_cap (L : ℕ) (f : ℕ → ℕ) (i : ℕ) : width L f i ≤ L :=
  (card_le_card (filter_subset _ _)).trans_eq (card_range L)

lemma width_mono (L : ℕ) (f : ℕ → ℕ) : Antitone (width L f) := by
  intro i k hik
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,hik.trans_lt (mem_filter.mp hj).2⟩

lemma width_iff (hf : Antitone f) : j < width L f i ↔ j < L ∧ i < f j := by
  constructor
  · intro h
    refine ⟨h.trans_le (width_cap _ _ _),?_⟩
    by_contra! he
    have hs : (range L).filter (fun k => i < f k) ⊆ range j := by
      intro k hk
      apply mem_range.mpr
      by_contra! hj
      exact ((hf hj).trans he).not_gt (mem_filter.mp hk).2
    exact h.not_ge ((card_le_card hs).trans_eq (card_range _))
  rintro ⟨hj,hi⟩
  have hs : range (j+1) ⊆ (range L).filter (fun k => i < f k) := by
    intro k hk
    have hkj := Nat.le_of_lt_succ (mem_range.mp hk)
    exact mem_filter.mpr ⟨mem_range.mpr (hkj.trans_lt hj),hi.trans_le (hf hkj)⟩
  exact (card_range (j+1)).symm.trans_le (card_le_card hs)

lemma width_filter (L : ℕ) (hf : Antitone f) (i : ℕ) :
    (range L).filter (fun j => i < f j) = range (width L f i) := by
  ext j
  rw [mem_filter,mem_range,mem_range,width_iff hf]

def histogram (L n : ℕ) (f : ℕ → ℕ) :=
  (Multiset.range n).map (width L f)

lemma histogram_positive (hf : Antitone f) (h : n ≤ f 0) (hl : 0 < L) :
    Positive (histogram L n f) := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hw
  exact (width_iff hf).mpr ⟨hl,(Multiset.mem_range.mp hi).trans_le h⟩

lemma histogram_cap (L n : ℕ) (f : ℕ → ℕ) : Cap (histogram L n f) L := by
  intro w hw
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hw
  exact width_cap _ _ _

lemma histogram_card (L n : ℕ) (f : ℕ → ℕ) : (histogram L n f).card = n := by
  simp [histogram]

lemma histogram_tall (hf : Antitone f) (h : f 0 ≤ n) (hj : j < L) :
    tall (histogram L n f) j = f j := by
  have he : (range n).filter (fun i => j < width L f i) = range (f j) := by
    ext i
    rw [mem_filter,mem_range,mem_range,width_iff hf]
    exact ⟨fun hh => hh.2.2,fun hi => ⟨hi.trans_le ((hf (Nat.zero_le j)).trans h),hj,hi⟩⟩
  rw [tall,histogram,Multiset.countP_map,← Finset.range_val]
  exact (congrArg Finset.card he).trans (card_range _)

lemma width_beyond (hf : Antitone f) (h : f 0 ≤ i) : width L f i = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hh
  exact h.not_gt ((width_iff hf).mp hh).2

#print axioms width_iff
#print axioms histogram_tall
end QuantumLearning.StopBridge.Prices
