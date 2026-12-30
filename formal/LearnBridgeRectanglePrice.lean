import LearnBridgeLagGeometric

/-!
# Local Fourier estimate without a taper
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel
namespace Dual

variable {p : ℕ} {d u r : ℝ} {q : ℤ → ℂ}
variable {F : ℝ → ℂ} {M : ℝ}
variable {l h r₁ r₂ : ℝ}

variable [CompleteSpace E]

theorem Ordered.power_price (o : Ordered I J l r₁ r₂) (hF : Expansion F q M)
    (hp : 1 ≤ p) (hd : 0 < d) (hu : 0 < u) (hq : Price p d q)
    (h : Test I f a) (k : Test J g b) (hi : volume.real I ≤ u^p)
    (hj : volume.real J ≤ u^p) (n : ℕ) :
    ‖∫ z in I ×ˢ J, lagPower F n f g z‖ ≤ (r₁+r₂)^n * (3*d*u*u^p*(a*b)) := by
  induction n generalizing f g a b with
  | zero =>
    simp only [lagPower,pow_zero,one_mul]
    exact damped_bound hF hp hd hu hq h k hi hj
  | succ n ih =>
    simp_rw [lagPower_succ F n l]
    rw [integral_add (o.power_int hF (o.after h) k n) (o.power_int hF h (o.before k) n)]
    refine (norm_add_le _ _).trans ((add_le_add (ih (o.after h) k)
      (ih h (o.before k))).trans_eq ?_)
    ring

theorem Ordered.rectangle (o : Ordered I J l r₁ r₂) (hF : Expansion F q M)
    (hp : 1 ≤ p) (hd : 0 < d) (hu : 0 < u) (hq : Price p d q)
    (h : Test I f a) (k : Test J g b) (hi : volume.real I ≤ u^p)
    (hj : volume.real J ≤ u^p) :
    ‖∫ z in I ×ˢ J, pairing F f g z‖ ≤ (3*d*u*u^p*(a*b))/(1-(r₁+r₂)) := by
  rw [div_eq_inv_mul]
  exact (o.series hF h k).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (add_nonneg o.positive o.positive') o.short).mul_right _)
    (o.power_price hF hp hd hu hq h k hi hj)

#print axioms Ordered.rectangle

end Dual
end QuantumLearning.Stationary
