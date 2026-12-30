import StopBridgeFixedPrice
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

lemma log_ratio {x : ℝ} (hx : 1 ≤ x) : 2 * (x-1) ≤ (x+1) * Real.log x := by
  let f (y : ℝ) := (y+1) * Real.log y - 2 * (y-1)
  have hd (y : ℝ) (hy : 1 ≤ y) :
      HasDerivAt f (Real.log y - 1 + y⁻¹) y := by
    have hp := zero_lt_one.trans_le hy
    have hl := ((hasDerivAt_id' y).add_const 1).fun_mul (Real.hasDerivAt_log hp.ne')
    have hr := ((hasDerivAt_id' y).sub_const 1).const_mul 2
    refine (hl.sub hr).congr_deriv ?_
    rw [add_mul y,mul_inv_cancel₀ hp.ne']
    ring
  have hm : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (f':=fun y => Real.log y - 1 + y⁻¹)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hp : 1 ≤ y := interior_subset hy
    linarith [Real.one_sub_inv_le_log_of_pos (zero_lt_one.trans_le hp)]
  have hh := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [f,Real.log_one,mul_zero,sub_self] at hh
  linarith

lemma log_midpoint {x : ℝ} (hx : 0 < x) :
    1 / (x+1) ≤ (Real.log (x+2) - Real.log x) / 2 := by
  have hh := log_ratio (show 1 ≤ (x+2)/x by rw [le_div_iff₀ hx]; linarith)
  rw [Real.log_div (by positivity) hx.ne'] at hh
  rw [div_le_iff₀ (by positivity)]
  field_simp at hh
  linarith

lemma shifted_nonneg (L : ℕ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ shifted L c := by
  unfold shifted
  exact sum_nonneg fun _ _ => by positivity

theorem shifted_midpoint (L : ℕ) {c : ℝ} (hc : 0 < c) :
    shifted L c ≤ Real.log (1 + 2*L / c) / 2 := by
  have he (j : ℕ) : 1 / (2*j + 1 + c:ℝ) ≤
      (Real.log (2*((j+1:ℕ):ℝ) + c) - Real.log (2*j + c)) / 2 := by
    rw [Nat.cast_succ,show 2*(j:ℝ)+1+c = 2*j+c+1 by ring,
      show 2*((j:ℝ)+1)+c = 2*j+c+2 by ring]
    exact log_midpoint (by positivity)
  refine (sum_le_sum (s:=range L) (fun j _ => he j)).trans_eq ?_
  rw [← sum_div,sum_range_sub (fun j : ℕ => Real.log (2*j+c))]
  rw [Nat.cast_zero,mul_zero,zero_add,← Real.log_div (by positivity) hc.ne',
    show (2*L+c)/c = 1 + 2*L/c by field_simp; ring]

lemma shifted_split (n : ℕ) : shifted (n+1) 0 = shifted n 2 + 1 := by
  rw [shifted,sum_range_succ',shifted]
  have he (j : ℕ) : 2 * ((j+1:ℕ):ℝ) + 1 + 0 = 2*(j:ℝ) + 1 + 2 := by push_cast; ring
  simp only [he,Nat.cast_zero,mul_zero,zero_add,add_zero,div_one]

theorem shifted_zero_upper (L : ℕ) : shifted L 0 ≤ 1 + Real.log L / 2 := by
  cases L with
  | zero => simp [shifted]
  | succ n =>
    rw [shifted_split,Nat.cast_succ]
    have hh := shifted_midpoint n (show (0:ℝ) < 2 by norm_num)
    rw [show (1:ℝ) + 2*n/2 = (n:ℝ)+1 by ring] at hh
    linarith

#print axioms shifted_midpoint
#print axioms shifted_zero_upper
end QuantumLearning.StopBridge.Prices
