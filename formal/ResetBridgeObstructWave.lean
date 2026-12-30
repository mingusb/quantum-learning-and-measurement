import ResetBridgeObstructRate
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


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}

variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real

def wave (a x y t : ℝ) := a + cos t * x + sin t * y

lemma wave_zero (a x y : ℝ) : wave a x y 0 = a + x := by simp [wave]

lemma wave_pi (a x y : ℝ) : wave a x y π = a - x := by simp [wave,sub_eq_add_neg]

lemma wave_shift (a x y θ : ℝ) :
    ∃ b c, ∀ t, wave a x y (θ+t) = wave a b c t := by
  refine ⟨cos θ*x + sin θ*y, -sin θ*x + cos θ*y,fun t => ?_⟩
  rw [wave,wave,cos_add,sin_add]
  ring

theorem wave_cone (h : ∀ t, 0 ≤ wave a x y t) : x^2 + y^2 ≤ a^2 := by
  let z : ℂ := ⟨-x,-y⟩
  have he : ‖z‖^2 = x^2 + y^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (-x)*(-x) + (-y)*(-y) = _
    ring
  rw [← he]
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    exact sq_nonneg _ |>.trans' (by norm_num)
  have hp := norm_pos_iff.mpr hz
  have h' := h z.arg
  rw [wave,Complex.cos_arg hz,Complex.sin_arg,
    show z.re = -x from rfl,show z.im = -y from rfl] at h'
  field_simp at h'
  have hle := le_of_mul_le_mul_right (show ‖z‖ * ‖z‖ ≤ a * ‖z‖ by
    nlinarith only [he,h']) hp
  exact pow_le_pow_left₀ hp.le hle _

lemma wave_derivative (h : ∀ t, 0 ≤ wave a x y t) :
    HasDerivAt (wave a x y) y 0 ∧ y^2 ≤ wave a x y 0 * wave a x y π := by
  constructor
  · simpa using! (((hasDerivAt_cos 0).mul_const x).const_add a).add
      ((hasDerivAt_sin 0).mul_const y)
  · rw [wave_zero,wave_pi]
    nlinarith only [wave_cone h]

structure Harmonic (V : Submodule ℝ (Mat n)) (F : ℝ → Mat n) : Prop where
  physical : ∀ t, proc V (F t)
  coeff : ∀ L : Mat n →ₗ[ℝ] ℝ, ∃ a x y, ∀ t, L (F t) = wave a x y t

omit [Nonempty n] [Fintype n] in
lemma Harmonic.shift (h : Harmonic V F) (L : Mat n →ₗ[ℝ] ℝ) (θ : ℝ) :
    ∃ a x y, ∀ t, L (F (θ+t)) = wave a x y t := by
  obtain ⟨a,b,c,he⟩ := h.coeff L
  obtain ⟨x,y,hs⟩ := wave_shift a b c θ
  exact ⟨a,x,y,fun t => (he _).trans (hs _)⟩

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.wave_cone
#print axioms QuantumLearning.Reset.Reuse.Compete.wave_derivative
#print axioms QuantumLearning.Reset.Reuse.Compete.Harmonic.shift
