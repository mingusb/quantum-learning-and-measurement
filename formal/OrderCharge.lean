import OrderCompare

/-!
# Weighted diagonal dominance and the absolute off-diagonal contributions
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {n : Type} [Fintype n] [DecidableEq n] {M : Mat n}

omit [Fintype n] in
def fee (M : Mat n) (s : n → ℝ) (i j : n) : ℝ :=
  if i = j then 0 else ‖M i j‖ * s j / s i

def charge (M : Mat n) (s : n → ℝ) (i : n) : ℝ := ∑ j, fee M s i j

theorem paid (p : (comparison M).PosSemidef) :
    ∃ s : n → ℝ, (∀ j, 0 < s j) ∧ ∀ i, charge M s i ≤ (M i i).re := by
  obtain ⟨v, h, b⟩ := positive_scale p (by
    intro i j ij
    simp [comparison,ij])
  refine ⟨v,h,fun i => ?_⟩
  have e : (comparison M *ᵥ v) i = ((M i i).re - charge M v i) * v i := by
    rw [sub_mul, charge, Finset.sum_mul,
      show (M i i).re * v i = ∑ j, if i = j then (M i i).re * v i else 0 by simp,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases ij : i = j
    · simp [comparison,fee,ij]
    · simp [comparison,fee,ij,(h i).ne']
  have q : 0 ≤ (comparison M *ᵥ v) i := b i
  rw [e] at q
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left q (h i))

theorem cross_size (u v g a b : ℝ) (hg : 0 ≤ g) (ha : 0 < a) (hb : 0 < b) :
    2*g*u*v ≤ g*b/a*u^2 + g*a/b*v^2 := by
  field_simp
  nlinarith only [mul_nonneg hg (sq_nonneg (b*u-a*v))]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.paid
#print axioms Phase.ThreeCalls.cross_size

