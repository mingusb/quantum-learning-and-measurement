import LearnBridgeModeMoments

/-!
# A uniformly selected real modulation has Bernoulli probability comparable to total power
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Readout
open scoped Classical
variable {G : ℝ}

namespace Tuning
variable (T : Tuning M G) (P Q : Spectrum ι M) (n : ℤ) (a b : Channel ι) {d : ℝ}
open Calibration ProductTest Samples
variable {k m : ℕ}

def scout := (T.pair a a).pilot (modulation n a)

def hit : Set.Icc (0:ℝ) 1 :=
  ⟨(T.scout n a).probability P,(T.scout n a).nonneg_probability P,(T.scout n a).probability_le P⟩

theorem hit_bounds :
    T.amp^2 * ‖P.component n a‖^2 / 2 ≤ (T.hit P n a).val ∧
    (T.hit P n a).val ≤ T.amp^2 * ‖P.component n a‖^2 := by
  have hl := (modulation n a).mass_low P _ (T.shift_small P n a (T.left a a))
  have hh := (modulation n a).mass_high P (T.pair a a).strength
  simp only [T.shift_norm P n a (T.left a a),mul_pow] at hl hh
  simp only [hit,scout,Budget.pilot_law]
  exact ⟨hl,hh⟩

variable [Nonempty ι]

def choice (ι : Type) [Fintype ι] [Nonempty ι] : Law (Channel ι) where
  p _ := (Fintype.card (Channel ι) : ℝ)⁻¹
  pos _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

def rate : Set.Icc (0:ℝ) 1 :=
  ⟨(choice ι).avg (fun i => (T.hit P n i).val),
    (choice ι).nonneg (fun i => (T.hit P n i).property.1),
    (choice ι).upper (fun i => (T.hit P n i).property.2)⟩

theorem mixture (f : Bool → ℝ) :
    (coin (T.rate P n)).avg f =
      (choice ι).avg (fun i => (coin (T.hit P n i)).avg f) := by
  have h (p : Set.Icc (0:ℝ) 1) : (coin p).avg f = p.val * f true + (1 - p.val)*f false := by
    simp [Law.avg,coin]
  simp only [h,Law.add,Law.right,Law.sub,Law.const,rate]

def sensitivity (ι : Type) [Fintype ι] :=
  T.amp^2 / (4 * Fintype.card (Channel ι))

theorem sensitivity_pos (ι : Type) [Fintype ι] [Nonempty ι] :
    0 < T.sensitivity ι := by
  unfold sensitivity
  have h := T.positive
  positivity

theorem rate_lower : T.sensitivity ι * P.both n ≤ (T.rate P n).val := by
  refine le_trans ?_ ((choice ι).mono fun i => (T.hit_bounds P n i).1)
  simp only [choice,Law.avg,← mul_sum,← sum_div,P.both_sum,sensitivity]
  exact le_of_eq (by ring)

theorem rate_upper : (T.rate P n).val ≤ T.amp^2 * P.both n := by
  apply Law.upper
  intro i
  exact (T.hit_bounds P n i).2.trans (mul_le_mul_of_nonneg_left
    ((P.component_le n i).trans (half_le_self (P.both_nonneg n))) (sq_nonneg _))

#print axioms mixture
#print axioms rate_lower
#print axioms rate_upper

end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
