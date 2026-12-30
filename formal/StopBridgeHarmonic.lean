import StopBridgeRatios
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

lemma reciprocal_succ (x : ℝ) (hx : 0 < x) :
    (x+1)⁻¹ ≤ Real.log (x+1) - Real.log x := by
  rw [← Real.log_div (by positivity) hx.ne']
  have he : (x+1)⁻¹ = 1 - ((x+1)/x)⁻¹ := by
    field_simp
    ring
  rw [he]
  exact Real.one_sub_inv_le_log_of_pos (by positivity)

lemma harmonic_bound (n : ℕ) (hn : 0 < n) : (harmonic n:ℝ) ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · simp [hz,harmonic_succ]
    have hp := Nat.pos_of_ne_zero hz
    rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
    linarith [ih hp,reciprocal_succ n (Nat.cast_pos.mpr hp)]

lemma harmonic_upto (h : n ≤ m) (hm : 0 < m) : (harmonic n:ℝ) ≤ 1 + Real.log m := by
  by_cases hz : n = 0
  · rw [hz,harmonic_zero,Rat.cast_zero]
    exact add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hm))
  have hp := Nat.pos_of_ne_zero hz
  exact (harmonic_bound n hp).trans (add_le_add le_rfl
    (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h)))

theorem Stock.ratio_bound (h : Stock B t) (hm : 0 < B.sum) :
    t.ratio ≤ 1 + (harmonic (B.card-1):ℝ) / 4 := by
  rw [Tree.ratio,h.fixed_cost,div_le_iff₀ ((Nat.cast_pos.mpr hm).trans_le (energy_ge B)),mul_comm]
  exact h.sorted (Cap.total B)

theorem fixed_upper (hm : 0 < m) : rho m ≤ Real.log m / 4 + 5/4 := by
  obtain ⟨B,t,he,h,hr⟩ := (fixed_max m).1
  subst m
  rw [← hr]
  refine (h.ratio_bound hm).trans ?_
  have hh := harmonic_upto ((Nat.sub_le B.card 1).trans h.positive.count) hm
  linarith

#print axioms Stock.ratio_bound
#print axioms fixed_upper
end QuantumLearning.StopBridge.Prices
