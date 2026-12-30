import CertFiniteEvery

/-!
# From a hard-budget exponent to confidence under the full lifetime constraint
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open Integrated.Cuts
open Real
variable {d S ε η : ℝ} {k n L t : ℕ}

theorem dual_upper (hd : 0 < d) (he : 0 < ε) (hs : 0 ≤ S) {v : ℝ} (hv : 0 ≤ v)
    (hn : Resources.cost d S ε * v ≤ n) :
    v ≤ Resources.score d S ε n := by
  have ht := (max_le_iff.mp (show max (Resources.linear d ε * v)
    (Resources.quadratic d S ε * v) ≤ n by
      rw [← max_mul_of_nonneg _ _ hv]; exact hn))
  have hh : 0 < 1 + S/d := by positivity
  rw [Resources.score]
  refine le_min ?_ ?_
  · have hl := ht.1
    rw [Resources.linear] at hl
    field_simp at hl ⊢
    linarith
  · have hl := ht.2
    rw [Resources.quadratic] at hl
    field_simp at hl ⊢
    linarith

theorem saturated (hd : 0 < d) (he : 0 < ε)
    (hk : d/ε ≤ S) : Resources.score d S ε n = n*ε/d := by
  rw [Resources.score,min_eq_left]
  have hl := (div_le_iff₀ he).mp hk
  have hh : 1 ≤ ε * (1+S/d) := by
    field_simp
    nlinarith only [hl,mul_pos hd he]
  have hq := mul_le_mul_of_nonneg_left hh (show 0 ≤ n*ε/d by positivity)
  rw [mul_one] at hq
  exact hq.trans_eq (by ring)

theorem cap_recedes (hd : 0 < d) (he : 0 < ε) (hn : 0 < n)
    (h : d/ε+1 ≤ n) (hb : S ≤ ((L-1:ℕ):ℝ)*k) :
    Resources.score d (Risk.trimmed S n k) ε n = Resources.score d S ε n := by
  rcases le_total S (((n-1:ℕ):ℝ)*k) with ht|ht
  · rw [Risk.trimmed,min_eq_left ht]
  rw [Risk.trimmed,min_eq_right ht]
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k
    simp only [Nat.cast_zero,mul_zero] at hb ht ⊢
    rw [le_antisymm hb ht]
  · have hv : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have hi : d/ε ≤ ((n-1:ℕ):ℝ)*k := by
      refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg _) hv)
      rw [Nat.cast_sub hn,Nat.cast_one]
      linarith only [h]
    rw [saturated hd he hi,saturated hd he (hi.trans ht)]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.dual_upper
#print axioms Phase.Certification.Finite.saturated
#print axioms Phase.Certification.Finite.cap_recedes

