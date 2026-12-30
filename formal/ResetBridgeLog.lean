import ResetBridgeInventory
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two elementary logarithmic increment bounds
-/

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory

open StopTail


lemma log_step {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    2*((y-x)/(y+x)) ≤ Real.log y - Real.log x ∧
      Real.log y - Real.log x ≤ (y-x)/x := by
  have hy' := hx.trans_le hy
  constructor
  · rcases hy.eq_or_lt with h|h
    · simp [h]
    let f := fun z => Real.log z - 2*((z-x)/(z+x))
    let g := fun z => z⁻¹ - 2*((1*(z+x)-(z-x)*1)/(z+x)^2)
    have hd (z) (hz : 0 < z) : HasDerivAt f (g z) z :=
      (Real.hasDerivAt_log hz.ne').sub
        ((((hasDerivAt_id' z).sub_const x).div ((hasDerivAt_id' z).add_const x)
          (by positivity)).const_mul 2)
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun z hz => (hd z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (hx.trans hz.1))
    have ht' := hx.trans ht.1
    have hnon : 0 ≤ g t := by
      unfold g
      field_simp
      nlinarith [sq_nonneg (t-x)]
    rw [he] at hnon
    have hle := (le_div_iff₀ (sub_pos.mpr h)).mp hnon
    simp only [f,zero_mul,sub_self,zero_div,mul_zero,sub_zero] at hle
    linarith
  · rw [← Real.log_div hy'.ne' hx.ne',sub_div,div_self hx.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hy' hx)

lemma log_below {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ Real.log y - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  rw [sub_div,div_self hy.ne']
  linarith

end QuantumLearning.ResetInventory

#print axioms QuantumLearning.ResetInventory.log_step
#print axioms QuantumLearning.ResetInventory.log_below
