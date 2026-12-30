import StopHullBound

/-!
# The attaining law and uniqueness for distinct positive widths

The root of each active tail is s 0 / s i. A trailing interval can
carry no mass even when it shares the last active cumulative width.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopHull
open StopTail

variable {n m i : ℕ} {A B s q : ℕ → ℝ} {x : ℝ}

namespace Certificate

variable (h : Certificate n A B x s m)
include h

theorem feasible : IsLaw n (law s m) := ⟨fun i _ => h.mass_nonneg i, h.mass_total⟩

theorem tail_eq (i : ℕ) : tail n (law s m) i = root s m i ^ 2 := by
  by_cases hi : i ≤ n
  · rw [tail, sum_Ico_eq_sub _ hi]
    unfold law
    rw [sum_range_sub', sum_range_sub']
    have he : root s m n = 0 := ite_eq_right (not_lt.mpr h.last)
    rw [he]
    ring
  · have he : m ≤ i := h.last.trans (le_of_not_ge hi)
    simp [tail, Ico_eq_empty_of_le (le_of_not_ge hi), root, not_lt.mpr he]

theorem sqrt_tail (i : ℕ) : √(tail n (law s m) i) = root s m i := by
  rw [h.tail_eq, Real.sqrt_sq (h.root_nonneg i)]

theorem charge_active {i : ℕ} (hi : i < n) (hw : 0 < width A i) : i < m :=
  lt_of_not_ge fun hm => hw.ne' (width_zero h.sorted h.span hm hi)

theorem response_eq : response n A (law s m) = s 0 := by
  have hu := h.unit
  calc
    _ = s 0 * charge A s n := by
      rw [response, charge, Finset.mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [h.sqrt_tail]
      rcases (width_nonneg h.sorted i).eq_or_lt with hw | hw
      · rw [← hw, zero_mul, zero_div, mul_zero]
      rw [root, ite_eq_left (h.charge_active (mem_range.mp hi) hw)]
      ring
    _ = _ := by rw [hu, mul_one]

theorem exact_value : objective n A B (law s m) = x := by
  refine (h.toDual.tight h.feasible).mpr ⟨?_, fun i _ hp => h.mass_contact i hp⟩
  intro i hi hw
  rw [h.response_eq, h.sqrt_tail, root, ite_eq_left (h.charge_active hi hw),
    mul_div_cancel₀ _ (h.positive i).ne']

theorem optimum : Optimal n A B x (law s m) :=
  ⟨h.feasible, h.exact_value, fun _ hw => h.toDual.upper hw⟩

theorem unique (hw : ∀ i < n, 0 < width A i) (hq : IsLaw n q)
    (he : objective n A B q = x) (hi : i < n) : q i = law s m i := by
  have hs := ((h.toDual.tight hq).mp he).1
  have h₀ := hs 0 hq.pos (hw 0 hq.pos)
  rw [hq.tail_zero, Real.sqrt_one, mul_one] at h₀
  have ht (j : ℕ) (hj : j ≤ n) : tail n q j = root s m j ^ 2 := by
    rcases hj.eq_or_lt with hj | hj
    · subst j
      simp [tail, root, not_lt.mpr h.last]
    have hh := (hs j hj (hw j hj)).trans h₀.symm
    have hr : √(tail n q j) = root s m j := by
      rw [root, ite_eq_left (h.charge_active hj (hw j hj)), eq_div_iff (h.positive j).ne', mul_comm]
      exact hh
    rw [← hr, Real.sq_sqrt (hq.tail_nonneg j)]
  rw [← tail_diff q hi, ht _ hi.le, ht _ hi]
  rfl

end Certificate

#print axioms Certificate.feasible
#print axioms Certificate.tail_eq
#print axioms Certificate.sqrt_tail
#print axioms Certificate.response_eq
#print axioms Certificate.exact_value
#print axioms Certificate.optimum
#print axioms Certificate.unique

end QuantumLearning.StopHull
