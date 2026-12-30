import PhaseDual

/-!
# A measured quadratic bound implies overlap of private states

These lemmas work outcome by outcome, including outcomes of zero
probability. The witness used in the quadratic bound has absolute
value at most one. No inverse of a density matrix is used.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology


def rootTest (p q : ℝ) := (Real.sqrt p - Real.sqrt q) / (Real.sqrt p + Real.sqrt q)

theorem rootTest_witness {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p-q)*rootTest p q = (Real.sqrt p-Real.sqrt q)^2 := by
  have h0 := Real.sqrt_nonneg p
  have h1 := Real.sqrt_nonneg q
  have he : p-q = (Real.sqrt p-Real.sqrt q)*(Real.sqrt p+Real.sqrt q) := by
    nlinarith only [Real.sq_sqrt hp,Real.sq_sqrt hq]
  unfold rootTest
  rw [he]
  by_cases h : Real.sqrt p + Real.sqrt q = 0
  · rw [h,div_zero,mul_zero,show Real.sqrt p - Real.sqrt q = 0 by linarith]
    norm_num
  · field_simp

theorem rootTest_cost {p q h a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hp : a*h ≤ p) (hq : b*h ≤ q) :
    (Real.sqrt a+Real.sqrt b)^2*(h*rootTest p q ^2) ≤
      (Real.sqrt p-Real.sqrt q)^2 := by
  have he : (Real.sqrt a + Real.sqrt b)*Real.sqrt h ≤ Real.sqrt p + Real.sqrt q := by
    rw [add_mul,←Real.sqrt_mul ha,←Real.sqrt_mul hb]
    exact add_le_add (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hq)
  have hx := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow, Real.sq_sqrt hh] at hx
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  rw [← mul_pow]
  unfold rootTest
  by_cases hn : Real.sqrt p + Real.sqrt q = 0
  · rw [hn,zero_mul,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [mul_div_cancel₀ _ hn]

theorem rootTest_bound {k : Type*} [Fintype k] {p q l : k → ℝ} {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hl : ∀ i, 0 ≤ l i) (hp : ∀ i, a * l i ≤ p i) (hq : ∀ i, b * l i ≤ q i)
    (hs : ∀ f : k → ℝ, (∑ i, (p i - q i)*f i)^2 ≤
      d * (Real.sqrt a+Real.sqrt b)^2 * ∑ i, l i * (f i)^2) :
    ∑ i, (Real.sqrt (p i)-Real.sqrt (q i))^2 ≤ d := by
  have he := hs (fun i => rootTest (p i) (q i))
  have hw (i : k) := rootTest_witness ((mul_nonneg ha (hl i)).trans (hp i))
    ((mul_nonneg hb (hl i)).trans (hq i))
  simp_rw [hw] at he
  rw [mul_assoc,Finset.mul_sum] at he
  have hu := he.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => rootTest_cost ha hb (hl i) (hp i) (hq i))) hd)
  by_contra! h
  nlinarith only [hu, h, hd]

end Phase.Metrology

#print axioms Phase.Metrology.rootTest_bound

