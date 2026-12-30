import StopBridgeTargetLifetime
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
namespace Transcript

variable {X Y : Type} [Fintype X] [Fintype Y]
    {P Q : X → ℝ} {R S : Y → ℝ} {p q d η : ℝ}

namespace Horizon
variable (T : Horizon) {c k : ℝ}

def expected := ∑' n : ℕ, ENNReal.ofReal ((n:ℝ) * T.mass n)

theorem expected_eq (ht : T.finite) : T.expected = ENNReal.ofReal T.mean :=
  (ENNReal.ofReal_tsum_of_nonneg (fun n =>
    mul_nonneg (Nat.cast_nonneg _) (T.mass_nonneg n)) ht).symm

theorem expected_bound (N : ℕ) : ENNReal.ofReal (T.consumed N) ≤ T.expected := by
  rw [consumed,ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (Nat.cast_nonneg _) (T.mass_nonneg n)) (T.consumed_summable N)]
  exact tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left n N)) (T.mass_nonneg n))

theorem limited (he : reliable T.approval η) :
    ∀ᶠ N in atTop, η ≤ T.accepted N :=
  (T.accepted_limit.eventually (lt_mem_nhds he.strict)).mono fun _ h => h.le

theorem entropy_limit (he : reliable T.approval η) (hc : 0 ≤ c)
    (hh : ∀ N, η ≤ T.accepted N →
      k * binary (T.accepted N) η ≤ c * T.consumed N) :
    ENNReal.ofReal (k * binary T.approval η) ≤ ENNReal.ofReal c * T.expected := by
  have hl := ((binary_continuous η).tendsto _).comp T.accepted_limit
  refine le_of_tendsto (ENNReal.tendsto_ofReal (hl.const_mul k)) ?_
  filter_upwards [T.limited he] with N hN
  refine (ENNReal.ofReal_le_ofReal (hh N hN)).trans ?_
  rw [ENNReal.ofReal_mul hc]
  exact mul_le_mul' le_rfl (T.expected_bound N)

theorem entropy_real (he : reliable T.approval η) (hc : 0 ≤ c) (ht : T.finite)
    (hh : ∀ N, η ≤ T.accepted N →
      k * binary (T.accepted N) η ≤ c * T.consumed N) :
    k * binary T.approval η ≤ c * T.mean := by
  have hi := T.entropy_limit he hc hh
  rw [T.expected_eq ht,← ENNReal.ofReal_mul hc] at hi
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (T.mean_nonneg ht))).mp hi

theorem log_real (he : reliable T.approval η) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (ht : T.finite) (hh : ∀ N, η ≤ T.accepted N →
      k * binary (T.accepted N) η ≤ c * T.consumed N) :
    k * log (1/η) ≤ 6 * c * T.mean := by
  have h := T.entropy_real he hc ht hh
  linarith only [h,mul_le_mul_of_nonneg_left (he.log_loss T.approval_mem) hk]

theorem gap_real (ht : T.finite) (hh : ∀ N, T.accepted N - η ≤ T.consumed N) :
    T.approval - η ≤ T.mean :=
  le_of_tendsto (T.accepted_limit.sub_const η) (.of_forall fun n =>
    (hh n).trans (T.consumed_le ht n))

#print axioms expected_bound
#print axioms entropy_limit
#print axioms log_real
#print axioms gap_real
end Horizon
end Transcript
end Phase.Certification.Integrated
