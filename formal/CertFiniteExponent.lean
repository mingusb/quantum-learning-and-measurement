import CertFiniteRounds

/-!
# Explicit exponent of a whole number of complete blocks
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

def bellPrice (d ε n : ℝ) := n * (ε^2/d)
def coherentPrice (d ε : ℝ) (n k t : ℕ) :=
  ((n/t:ℕ):ℝ) * blockGain d k t ε

theorem small_time (hd : 0 < d) (he : 0 < ε)
    (h : (t:ℝ)*k*ε/d ≤ 2) :
    blockGain d k t ε = (((t:ℝ)*k*ε/(18*d))^2) / (2704*k) := by
  have hl : (t:ℝ)*k*ε/(18*d) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    rw [div_le_iff₀ hd] at h
    linarith only [hd,h]
  exact congrArg (· / (2704*(k:ℝ)))
    (min_eq_right (pow_le_one₀ (by positivity) hl (n := 2)))

theorem price_floor (hd : 0 < d) (he : 0 < ε) (hk : 0 < k)
    (ht : 0 < t) (hn : t ≤ n) (h : (t:ℝ)*k*ε/d ≤ 2) :
    bellPrice d ε n * ((t:ℝ)*k / d) ≤ 1752192 * coherentPrice d ε n k t := by
  rw [coherentPrice,small_time hd he h,bellPrice]
  have hp : 0 < (k:ℝ) := by positivity
  have hg := mul_le_mul_of_nonneg_right (rounds_size ht hn)
    (show 0 ≤ (ε^2/d) * ((t:ℝ)*k/d) by positivity)
  rw [mul_assoc]
  refine hg.trans_eq ?_
  field_simp
  ring

theorem split_score (hd : 0 < d) (he : 0 < ε) :
    Resources.score d S ε n ≤ bellPrice d ε n * (1 + min S (d/ε) / d) := by
  rcases le_total S (d/ε) with h|h
  · rw [min_eq_left h,Resources.score,bellPrice,← mul_div_assoc]
    exact min_le_right _ _
  · rw [min_eq_right h,Resources.score,bellPrice]
    refine (min_le_left _ _).trans ?_
    field_simp
    nlinarith [show 0 ≤ (n:ℝ)*ε by positivity]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.small_time
#print axioms Phase.Certification.Finite.price_floor
#print axioms Phase.Certification.Finite.split_score

