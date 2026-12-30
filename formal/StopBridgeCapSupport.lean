import StopBridgeCapUpper
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace CoherenceLimit
open Budget
variable {d : Choices} {u : ℕ → Tree} {w : ℕ → ℝ} {v : ℝ}


def packed (w : ℕ → ℝ) (i : ℕ) := w (i-1)

def Supported (L : ℕ) (d : Choices) (w : ℕ → ℝ) :=
  ∀ j < L, 0 < w j → j+1 ∈ d.set

lemma packed_nonneg (h : d.last ≤ L) (hw : IsLaw L w) (hi : i ∈ d.set) :
    0 ≤ packed w i := by
  obtain ⟨h1,h2⟩ := durations_iff.mp (subset_of_last h hi)
  exact hw.nonneg _ (by omega : i-1 < L)

lemma Supported.sum (ha : Supported L d w) (h : d.last ≤ L) (hw : IsLaw L w) (f : ℕ → ℝ) :
    ∑ i ∈ d.set, packed w i * f i = ∑ j ∈ range L, w j * f (j+1) := by
  have he : ∑ i ∈ d.set, packed w i * f i = ∑ i ∈ durations L, packed w i * f i := by
    refine sum_subset (subset_of_last h) (fun i hi hn => ?_)
    obtain ⟨h1,h2⟩ := durations_iff.mp hi
    have hl : i-1 < L := by omega
    rcases (hw.nonneg _ hl).eq_or_lt with hz|hp
    · simp [packed,← hz]
    have hm := ha _ hl hp
    rw [Nat.sub_add_cancel h1] at hm
    exact (hn hm).elim
  rw [he,duration_sum]
  simp only [packed,Nat.add_sub_cancel]

lemma Supported.weights (ha : Supported L d w) (h : d.last ≤ L) (hw : IsLaw L w) :
    Weights d.set (packed w) := by
  refine ⟨fun _ hi => packed_nonneg h hw hi,?_⟩
  simpa only [mul_one,hw.mass] using ha.sum h hw (fun _ => 1)

lemma Supported.reward (ha : Supported L d w) (h : d.last ≤ L) (hw : IsLaw L w) :
    Prices.reward L d.set (packed w) = StopCap.reward L w := by
  have he (j : ℕ) : reach d.set (packed w) j = tail L w j := by
    rw [reach_mark,ha.sum h hw (fun i => mark i j)]
    have hh : shiftLaw (packed w) = w := by funext i; simp [shiftLaw,packed]
    have hx := shift_tail L (packed w) j
    rw [hh,reach_mark,duration_sum] at hx
    simpa only [packed,Nat.add_sub_cancel] using hx
  simp only [Prices.reward,spanSum,he,StopCap.reward]

theorem uses (hu : StopCap.Uses L B v) (ht : Stock B t) (hc : Cap B L) :
    v ≤ t.stopped := by
  induction hu generalizing t with
  | done => exact t.nonneg
  | @block B w c k hk ha _ ih =>
    cases t with
    | endRun =>
      have hp : 0 < w k := hk.final_mass.symm ▸ hk.pos
      have hx := ha _ hk.lt hp
      simp [ht.empty] at hx
    | node d u =>
      have hl := ht.limit hc
      have hs : Supported L d w := fun j hj hp => ht.available.mpr (ha j hj hp)
      have hb := Tree.policy d u hl (hs.weights hl hk.law)
      rw [hs.reward hl hk.law,hs.sum hl hk.law (fun i => (u i).stopped)] at hb
      rw [StopFilter.unit_information hk]
      refine le_trans (add_le_add le_rfl (sum_le_sum ?_)) hb
      intro j hj
      have hj' := mem_range.mp hj
      rcases (hk.law.nonneg _ hj').eq_or_lt with hz|hp
      · simp [← hz]
      exact mul_le_mul_of_nonneg_left
        (ih j hj' hp (ht.child (hs j hj' hp)) (hc.erase _)) hp.le

#print axioms Supported.reward
#print axioms uses
end CoherenceLimit
end QuantumLearning.StopBridge.Prices
