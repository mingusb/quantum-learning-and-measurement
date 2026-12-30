import StopBridgePilotTail
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f h : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}


def phasor (θ : ℝ) := Complex.exp (θ * Complex.I)

@[simp] theorem norm_phasor (θ : ℝ) : ‖phasor θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] theorem phasor_re (θ : ℝ) : (phasor θ).re = Real.cos θ := Complex.exp_ofReal_mul_I_re _

@[simp] theorem phasor_im (θ : ℝ) : (phasor θ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im _

theorem chord_eq (x y : ℝ) : chord (x-y) = ‖phasor x - phasor y‖^2 := by
  rw [chord,Real.cos_sub,Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
    norm_phasor,norm_phasor,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    phasor_re,phasor_re,phasor_im,phasor_im]
  ring

theorem argument (z : ℂ) (θ : ℝ) :
    |wrap (θ-z.arg)| ≤ π * ‖z - phasor θ‖ := by
  have hr : ‖z - phasor z.arg‖ = |‖z‖ - 1| := by
    have hh : z - phasor z.arg = ((‖z‖ : ℂ) - 1) * phasor z.arg := by
      rw [sub_mul,one_mul,phasor,Complex.norm_mul_exp_arg_mul_I]
    rw [hh,norm_mul,norm_phasor,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  have hs : ‖phasor θ - phasor z.arg‖ ≤ 2 * ‖z - phasor θ‖ := by
    have ha := abs_norm_sub_norm_le z (phasor θ)
    rw [norm_phasor] at ha
    have hh := norm_sub_le (phasor θ-z) (phasor z.arg-z)
    rw [sub_sub_sub_cancel_right,norm_sub_rev (phasor θ) z,norm_sub_rev (phasor z.arg) z,hr] at hh
    linarith only [ha,hh]
  refine le_of_sq_le_sq ?_ (by positivity : 0 ≤ π * ‖z - phasor θ‖)
  rw [sq_abs,← angular]
  refine (angular_chord _).trans ?_
  rw [chord_eq]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2)
    (sq_nonneg (π/2))).trans_eq (by ring)

theorem argument_bound (z : ℂ) (hc : |z.re - Real.cos θ| ≤ ε)
    (hs : |z.im - Real.sin θ| ≤ ε) :
    |wrap (θ - z.arg)| ≤ 8 * ε := by
  have hh := Complex.norm_le_abs_re_add_abs_im (z - phasor θ)
  rw [Complex.sub_re,Complex.sub_im,phasor_re,phasor_im] at hh
  have hb := hh.trans (add_le_add hc hs)
  exact (argument _ _).trans ((mul_le_mul Real.pi_le_four hb (norm_nonneg _) (by norm_num)).trans_eq
    (by ring))

#print axioms chord_eq
#print axioms argument
#print axioms argument_bound
end QuantumLearning.StopBridge.Circle
