import CertFiniteExponent

/-!
# One deterministic choice between the two designs works for all alternatives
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

def choosePrice (d S ε : ℝ) (n k : ℕ) :=
  max (bellPrice d ε n) (coherentPrice d ε n k (duration d S ε n k))

theorem choose_bound (hd : 0 < d) (he : 0 < ε) (he' : ε ≤ 1)
    (hk : 0 < k) (hd' : (k:ℝ) ≤ d) (hn : 0 < n) (hs : 0 ≤ S) :
    Resources.score d (Risk.trimmed S n k) ε n / 1752193 ≤ choosePrice d S ε n k := by
  let t := duration d S ε n k
  have ht : 0 < t := duration_pos hd hk he
  have hf : t ≤ n := le_trans (min_le_left _ _) (fit_duration hn
    (le_min hs (by positivity)) hk (min_le_right _ _))
  have hh := price_floor hd he hk ht hf (duration_scale hd hk he hd' he')
  have hp : 0 ≤ bellPrice d ε n := by unfold bellPrice; positivity
  have h₁ := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (duration_covers (S := S) (n := n) (ε := ε) (d := d) hk)
      hd.le) hp
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1752193)]
  refine le_trans (split_score hd he) ?_
  rw [mul_add,mul_one]
  have hl : bellPrice d ε n ≤ choosePrice d S ε n k := le_max_left _ _
  have hr : coherentPrice d ε n k t ≤ choosePrice d S ε n k := le_max_right _ _
  linarith only [hl,hr,h₁.trans hh]

theorem zero_cap (hs : 0 ≤ S) (hd : 0 < d) (he : 0 < ε) :
    Resources.score d (Risk.trimmed S n 0) ε n / 1752193 ≤ bellPrice d ε n := by
  simp only [Risk.trimmed,Nat.cast_zero,mul_zero,min_eq_right hs,Resources.score,
    zero_div,add_zero,mul_one,bellPrice,mul_div_assoc]
  refine (div_le_self (by positivity) (by norm_num)).trans (min_le_right _ _)

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.choose_bound
#print axioms Phase.Certification.Finite.zero_cap

