import StopBridgeTranscriptLaw
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
namespace Transcript

variable {X Y : Type} [Fintype X] [Fintype Y]
    {P Q : X → ℝ} {R S : Y → ℝ} {p q d η : ℝ}

theorem split_summand (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 < a → 0 < b) :
    summand (p*a) (q*b) = (p*log (p/q)-p)*a + q*b + p*(a*log (a/b)) := by
  rcases ha.eq_or_lt with he | he
  · simp [← he,summand]
  have hh := hb he
  rw [summand,mul_div_mul_comm,log_mul (by positivity) (by positivity)]
  ring

theorem Law.scaled_sum (hP : Law P) (hQ : Law Q) (hp : 0 < p) (hq : 0 < q)
    (hs : Supported P Q) :
    (∑ x, summand (p * P x) (q * Q x)) =
      summand p q + p * ∑ x, P x * log (P x/Q x) := by
  simp only [fun x => split_summand hp hq (hP.pos x) (hs x),
    sum_add_distrib,← Finset.mul_sum,hP.total,hQ.total,mul_one]
  rfl

theorem Law.scaled_positive (hP : Law P) (hQ : Law Q) (hp : 0 < p) (hq : 0 < q) :
    divergence (fun x => p*P x) (fun x => q*Q x) =
      klTerm p q + ENNReal.ofReal p * divergence P Q := by
  by_cases hs : Supported P Q
  · have ht : Supported (fun x => p*P x) (fun x => q*Q x) :=
      fun x hx => mul_pos hq (hs x (pos_of_mul_pos_right hx hp.le))
    rw [supported_finite (fun x => mul_nonneg hp.le (hP.pos x))
      (fun x => mul_nonneg hq.le (hQ.pos x)) ht,hP.scaled_sum hQ hp hq hs,summand,
      ENNReal.ofReal_add (klTerm_nonneg hp.le hq.le (fun _ => hq))
        (mul_nonneg hp.le (hP.nonnegative hQ hs)),ENNReal.ofReal_mul hp.le,
      hP.finite hQ hs,klTerm_finite hp.le (fun _ => hq)]
  obtain ⟨x,hx,hz⟩ := support_failure hQ.pos hs
  rw [divergence_infinite hQ.pos hs,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hp),
    add_top]
  exact divergence_top (x:=x) (mul_pos hp hx) (by simp [hz])

theorem Law.scaled (hP : Law P) (hQ : Law Q) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    divergence (fun x => p*P x) (fun x => q*Q x) =
      klTerm p q + ENNReal.ofReal p * divergence P Q := by
  rcases hp.eq_or_lt with hp | hp
  · simp only [← hp,divergence,zero_mul,klTerm_zero,ENNReal.ofReal_zero,add_zero]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg hq (hQ.pos x)),
      ← Finset.mul_sum,hQ.total,mul_one]
  rcases hq.eq_or_lt with hq | hq
  · obtain ⟨x,hx⟩ := hP.some
    rw [← hq,klTerm_singular hp,top_add]
    exact divergence_top (x:=x) (mul_pos hp hx) (zero_mul _)
  exact hP.scaled_positive hQ hp hq

#print axioms Law.scaled_positive
#print axioms Law.scaled
end Transcript
end Phase.Certification.Integrated
