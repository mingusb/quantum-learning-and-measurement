import PaperAuditNineTest
import PaperAuditNineSlack

/-!
# A uniform strict comparison before taking any mixtures
-/

noncomputable section
namespace QuantumLearning.Several

set_option maxHeartbeats 600000

open Nine WordContour
variable {ι Ω : Type*} [Fintype Ω] {slots : Ω → Finset ι} {M : ℝ}

lemma sharper_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : ℂ → E} {J : ℝ} (hM : 0 < M) (ha : ∀ z, AnalyticAt ℂ A z)
    (h₀ : ‖A 0‖^2 = 1) (hj : J ≤ 4*‖deriv A 0‖^2)
    (hb : ∀ z : ℂ, ‖A z‖^2 ≤ Real.exp
      (max (‖z / (radius M : ℂ)‖^2) |(z / (radius M : ℂ)).im| * 1.706)) :
    J < 8.982*M^2 := by
  have hr : (radius M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (radius_pos hM).ne'
  have ht : 1 + J/4 * (3*radius M/5)^2 < 1 + (8.982/4)*(27/40)^2 := by
    refine lt_of_le_of_lt (contour_bound ha h₀ hj ?_) scheduling_slack
    intro w
    have h := hb ((radius M : ℂ)*w)
    rwa [mul_div_cancel_left₀ _ hr] at h
  unfold radius at ht
  field_simp at ht
  linarith only [ht]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem strict_control {J : ℝ} {A : ℂ → E} (hM : 0 < M)
    (h : Controlled slots M J A) : J < 8.982*M^2 := by
  obtain ⟨ha,h₀,hj,k,s,d,hk,hs,hw,hb⟩ := h
  apply sharper_bound hM ha h₀ hj
  intro z
  obtain ⟨w,hw',hn,h⟩ := hb z
  exact h.trans (weighted_products ((sq_nonneg _).trans (le_max_left _ _)) hk
    (fun a => sum_estimate hM (hs a) (hw a)) hw' hn)

open Filter Topology

/-- Allow an arbitrarily small increase of the design bound. This also
covers M = 0. The amplitude and the chosen gauges may depend on the radius. -/
theorem strict_limit {J : ℝ} (hM : 0 ≤ M)
    (h : ∀ m : ℝ, M < m → ∃ A : ℂ → E, Controlled slots m J A) : J ≤ 8.982*M^2 := by
  have ht : Tendsto (fun x : ℝ => 8.982*x^2) (𝓝[>] M) (𝓝 (8.982*M^2)) :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with m hm
  obtain ⟨A,ha⟩ := h m hm
  exact (strict_control (hM.trans_lt hm) ha).le

#print axioms sharper_bound
#print axioms strict_control
#print axioms strict_limit
end QuantumLearning.Several
