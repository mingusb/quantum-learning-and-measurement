import ResetBridgeFitRealStage
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}
variable {A B W : Mat n} {u v : ℂ}

def powered (m : ℕ) (v : Slots V → Mat n) (X : Mat n) (i : Slots V) :=
  z (v i) X ^ depth m

omit [Nonempty n] in
lemma errors_unwrap (hm : 0 < m) (hx : X ∈ possible V m Y) (hw : W ∈ possible V m Y)
    {v : Slots V → Mat n} (hv : ∀ i, v i ∈ low V m Y) :
    (depth m:ℝ)^2 * (∑ i, ‖z (v i) (X-W)‖ ^ 2) ≤
      4 * errors Finset.univ (powered m v X) (powered m v W) := by
  rw [errors,Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (by positivity) (unwrap hm hx hw (hv i)) 2
  rw [risk,norm_sub_rev,z_sub,powered,powered]
  linarith only [h]

lemma scale_phase {r : ℝ} (hm : 0 < m) (he : 0 ≤ η)
    (h : (depth m:ℝ)^2 * r^2 ≤ η^2/1024) : r ≤ η/2 * (1/(m:ℝ)) := by
  have hs : (m:ℝ) ≤ 16 * depth m := by exact_mod_cast length_le m
  have hs' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2)
    (sq_nonneg r)
  have hsq : ((m:ℝ)*r)^2 ≤ (η/2)^2 := by linarith only [hs',h]
  have hpos : 0 ≤ η/2 := by positivity
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity), mul_comm]
  exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hpos))

omit [Nonempty n] in
lemma enough_phase (hm : 0 < m) (he : 0 ≤ η)
    (hx : X ∈ possible V m Y) (hw : W ∈ possible V m Y)
    {v : Slots V → Mat n} (hv : ∀ i, v i ∈ low V m Y)
    (hs : ∀ Z ∈ low V m Y, ∀ D ∈ space V,
      ‖z Z D‖ ^ 2 ≤ 2 * ∑ i, ‖z (v i) D‖ ^ 2)
    (he' : errors Finset.univ (powered m v X) (powered m v W) ≤ 4*(η^2/32768)) :
    ∀ Z ∈ low V m Y, ‖z Z X - z Z W‖ ≤ η/2 * (1/(m:ℝ)) := by
  intro Z hz
  rw [← z_sub]
  apply scale_phase hm he
  have h := hs Z hz _ (difference hx.1 hw.1)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (depth m:ℝ)),
    errors_unwrap hm hx hw hv, he']

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.enough_phase
