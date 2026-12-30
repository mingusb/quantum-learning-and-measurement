import PaperAuditQuotaBinomial
import PaperAuditQuotaAtom

/-!
# A largest binomial mass lies within one of the mean
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {n k m : ℕ} {a : ℝ}

lemma mass_pos (ha : a ∈ Set.Ioo (0:ℝ) 1) (hk : k ≤ n) :
    0 < mass n a k := by
  have hu := sub_pos.mpr ha.2
  have hl := ha.1
  have hc := Nat.choose_pos hk
  unfold mass
  positivity

lemma adjacent (hk : k < n) (a : ℝ) :
    (mass n a (k+1) - mass n a k) * ((k:ℝ)+1) * (1-a) =
      mass n a k * (((n:ℝ)+1)*a - (k+1)) := by
  have h : ((n.choose (k+1)):ℝ) * ((k:ℝ)+1) =
      (n.choose k:ℝ)*((n:ℝ)-k) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq n k
  have hs : (1-a)^(n-(k+1)) * (1-a) = (1-a)^(n-k) := by
    rw [← pow_succ, show n-(k+1)+1 = n-k by omega]
  have hm : mass n a (k+1) * ((k:ℝ)+1) * (1-a) = mass n a k * ((n:ℝ)-k)*a := by
    unfold mass
    rw [pow_succ a k]
    calc
      _ = ((n.choose (k+1)):ℝ) * ((k:ℝ)+1) * a^k * a *
          ((1-a)^(n-(k+1)) * (1-a)) := by ring
      _ = _ := by rw [h, hs]; ring
  linear_combination hm

theorem mode (n : ℕ) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ k ≤ n, (∀ i ≤ n, mass n a i ≤ mass n a k) ∧
      (k:ℝ) ≤ ((n:ℝ)+1)*a ∧ ((n:ℝ)+1)*a ≤ (k:ℝ)+1 := by
  obtain ⟨k,hk,hm⟩ := exists_max_image (range (n+1)) (mass n a)
    (nonempty_range_iff.mpr (by omega))
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  refine ⟨k,hkn,fun i hi => hm _ (mem_range.mpr (by omega)),?_,?_⟩
  · cases k with
    | zero =>
      have := ha.1
      simp
      positivity
    | succ k =>
      have hi : k < n := hkn
      have hs := hm k (mem_range.mpr (by omega))
      have hh := adjacent hi a
      have hl := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs)
        (by positivity : (0:ℝ) ≤ k+1)) (sub_nonneg.mpr ha.2.le)
      rw [hh] at hl
      have hv := nonneg_of_mul_nonneg_right hl (mass_pos ha hi.le)
      push_cast
      linarith only [hv]
  · rcases hkn.eq_or_lt with rfl | hi
    · exact mul_le_of_le_one_right (by positivity) ha.2.le
    · have hs := hm (k+1) (mem_range.mpr (by omega))
      have hu := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
        (by positivity : (0:ℝ) ≤ k+1)) (sub_nonneg.mpr ha.2.le)
      rw [adjacent hi] at hu
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hu (mass_pos ha hi.le))

#print axioms mass_pos
#print axioms adjacent
#print axioms mode
end QuantumLearning.PaperAudit.Quota
