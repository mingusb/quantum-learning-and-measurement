import CertArc

/-!
# Degree budget for common forward-query paths
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Certification

open Metric Set

variable {ι ω : Type} [Fintype ι] [Fintype ω]

/-- Grouping a common multilinear amplitude by the number of visits
to a marked coordinate leaves no dependence on a causal order. -/
def arcValue (c : ω → ℂ) (r : ι → ω → ℕ) (i : ι) (z : ℂ) : ℂ :=
  ∑ w, c w * z ^ (r i w)

theorem forward_degree {n : ℕ} {r : ι → ω → ℕ}
    (hr : ∀ w, ∑ i, r i w = n) {c : ω → ℂ} (hc : ∑ w, c w = 1) :
    ∑ i, ∑ w, c w * (r i w : ℂ) = (n:ℂ) := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,← Nat.cast_sum,hr,← Finset.sum_mul,hc,one_mul]

omit [Fintype ι] in
lemma arc_derivative (c : ω → ℂ) (r : ι → ω → ℕ) (i : ι) (z : ℂ) :
    HasDerivAt (arcValue c r i) (∑ w, c w * ((r i w : ℂ)* z^(r i w - 1))) z :=
  HasDerivAt.fun_sum (A := fun w y => c w * y ^ (r i w))
    (fun w _ => (hasDerivAt_pow (r i w) z).const_mul (c w))

theorem forward_budget {n : ℕ} {r : ι → ω → ℕ}
    (hr : ∀ w, ∑ i, r i w = n) {c : ω → ℂ} (hc : ∑ w, c w = 1)
    {s u a : ℝ} (hs : 0 < s) (hu : 3*u^2 ≤ s^2*(1-u^2)) (ha : 0 ≤ a)
    (hb : ∀ i z, ‖z‖ = 1 → ‖arcValue c r i z‖ ≤ 1)
    (ht : ∀ i z, ‖z‖ = 1 → 2*u ≤ ‖1-z‖ → ‖arcValue c r i z‖ ≤ Real.exp (-a)) :
    (Fintype.card ι:ℝ)*a/(6*s) ≤ n := by
  have H (i : ι) := arc_cost hs hu ha
    (f := arcValue c r i)
    (fun z _ => (arc_derivative c r i z).differentiableAt.differentiableWithinAt)
    (arc_derivative c r i 1) (by simp [arcValue,hc]) (hb i) (ht i)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => H i)
  simp only [one_pow,mul_one,← Complex.re_sum,forward_degree hr hc,Complex.natCast_re,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  rw [mul_div_assoc]
  exact hh

variable [DecidableEq ι] {n : ℕ}

/-- The scalar phase exponent on a diagonal word of length n. -/
def visits (i : ι) (w : Fin n → ι) : ℕ := ∑ j, if w j = i then 1 else 0

lemma visit_count (w : Fin n → ι) : ∑ i, visits i w = n := by
  unfold visits
  rw [Finset.sum_comm]
  simp

def doubleVisits (σ : Equiv.Perm ι) (i : ι) (w : Fin n → ι) :=
  visits i w + 2 * visits (σ i) w

lemma double_count (σ : Equiv.Perm ι) (w : Fin n → ι) :
    ∑ i, doubleVisits σ i w = 3 * n := by
  unfold doubleVisits
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Equiv.sum_comp σ
      (fun i => visits i w),visit_count]
  omega

end Phase.Certification

#print axioms Phase.Certification.forward_budget
#print axioms Phase.Certification.visit_count
#print axioms Phase.Certification.double_count

