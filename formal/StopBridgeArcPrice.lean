import StopBridgeArcIntegral
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X : Type} [Fintype X] {L : X → ℝ → ℝ≥0∞} {k c ε η ρ : ℝ}

theorem aperture.mass_nonneg (hr : aperture r) : 0 ≤ cos r / (π * sin r) := by
  have hh : 0 < sin r := sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2,pi_pos])
  exact div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hr.1,pi_pos],hr.2⟩) (by positivity)

theorem aperture.lower (hr : aperture r) (T : ℝ → ℝ≥0∞)
    (hl : ∀ t ∈ segment r, ENNReal.ofReal k ≤ T t) :
    ENNReal.ofReal (cos r / (π*sin r) * k) ≤ weighted T := by
  rw [ENNReal.ofReal_mul hr.mass_nonneg,← hr.mass,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set (μ:=volume) (f:=fun t => ENNReal.ofReal (density t) * T t)
    hr.subset)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (s:=segment r) measurableSet_Ioc] with t ht
  exact mul_le_mul' le_rfl (hl t ht)

theorem aperture.price (hr : aperture r) (hc : 0 ≤ c)
    (hu : (∑ x, weighted (L x)) ≤ ENNReal.ofReal c)
    (hl : ∀ x t, t ∈ segment r → ENNReal.ofReal k ≤ L x t) :
    (Fintype.card X:ℝ) * cos r / (π*sin r) * k ≤ c := by
  have h := (sum_le_sum (s:=univ) fun x _ => hr.lower (L x) (hl x)).trans hu
  rw [sum_const,card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)] at h
  rw [mul_div_assoc,mul_assoc]
  exact (ENNReal.ofReal_le_ofReal_iff hc).mp h

theorem shift_price (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 ≤ c)
    (hu : (∑ x, weighted (L x)) ≤ ENNReal.ofReal c)
    (hl : ∀ x t, 2*ε ≤ ‖circle t - 1‖ → ENNReal.ofReal k ≤ L x t) :
    (Fintype.card X:ℝ) * √(1-ε^2) / (π*ε) * k ≤ c := by
  have hr : aperture (arcsin ε) := ⟨arcsin_pos.mpr he,arcsin_le_pi_div_two _⟩
  have hs := sin_arcsin (by linarith) he'
  simpa only [cos_arcsin,hs] using hr.price hc hu (k:=k)
    (fun x t ht => hl x t (by rw [← hs];exact hr.qualifies ht))

theorem cyclic_price (hc : 0 ≤ c)
    (hu : (∑ x, weighted (L x)) ≤ ENNReal.ofReal c)
    (hl : ∀ x t, cos t ≤ 0 → ENNReal.ofReal k ≤ L x t) :
    (Fintype.card X:ℝ) / π * k ≤ c := by
  have hr : aperture (π/4) := ⟨by positivity,by linarith [pi_pos]⟩
  have h := hr.price hc hu (k:=k) (fun x t ht => hl x t (segment_far ht))
  rw [cos_pi_div_four,sin_pi_div_four,mul_div_mul_right _ _ (by positivity)] at h
  exact h

#print axioms aperture.price
#print axioms shift_price
#print axioms cyclic_price
end Phase.Certification.Integrated
