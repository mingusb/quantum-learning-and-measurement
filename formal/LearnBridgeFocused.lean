import LearnBridgeDiagonalIntegral

/-!
# The exact two conditional environment propagators in a focused window
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

def modulate (x : ℝ) (f : ℝ → ℝ) (t : ℝ) := x * f t

theorem envelope_modulate (hx : |x| ≤ 1) (hf : Envelope f) : Envelope (modulate x f) := by
  refine ⟨measurable_const.mul hf.1,fun t => ?_⟩
  rw [modulate, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf.2 t)).trans hx

omit [CompleteSpace E] in
theorem focus_diag (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) (x t : ℝ) :
    focus M j (modulate x f) t =
      diag ((x:ℂ) • generator M j f t) (((-x : ℝ):ℂ) • generator M j f t) := by
  rw [focus, modulate, component, ← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_neg,
    generator, weighted, lift_diag]
  change _ • (_ • ((diag (1:Op E) (-1)) * _)) = _
  rw [← diag_mul, one_mul, neg_one_mul, ← diag_smul, ← diag_smul]
  simp only [smul_neg, neg_smul, smul_smul]
  congr 1 <;> module

omit [CompleteSpace E] in
theorem iter_modulated_product (F : ℝ → Op E) (l t x : ℝ) (n : ℕ) :
    ((x:ℂ) • F t) * ((x:ℂ)^n • iter F l n t) =
      (x:ℂ)^(n+1) • (F t * iter F l n t) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']

theorem focus_iter (M : Bath E a) (j : Fin 3) (hf : Envelope f) (l r x : ℝ) (n : ℕ) :
    iter (focus M j (modulate x f)) l n r =
      diag ((x:ℂ)^n • iter (generator M j f) l n r)
        (((-x : ℝ):ℂ)^n • iter (generator M j f) l n r) := by
  induction n generalizing r with
  | zero => simp only [iter_zero, pow_zero, one_smul, diag_one]
  | succ n ih =>
    have hi := (generator_limited M j hf).integrable l r n
    rw [iter_succ]
    simp_rw [ih, focus_diag, ← diag_mul, iter_modulated_product]
    have hit (c : ℂ) : IntegrableOn (fun t => c •
        (generator M j f t * iter (generator M j f) l n t)) (Set.Ico l r) :=
      Integrable.smul c hi
    rw [diag_integral (hit _) (hit _), integral_smul, integral_smul, iter_succ]

theorem focus_evolve (M : Bath E a) (j : Fin 3) (hf : Envelope f) (hl : l ≤ r) (hx : |x| ≤ 1) :
    evolve (focus M j (modulate x f)) l r =
      diag (value (terms (generator M j f) l r) x)
        (value (terms (generator M j f) l r) (-x)) := by
  have hu := (generator_limited M j hf).controlled ContinuousLinearMap.norm_id_le hl
  simp only [evolve, value, terms, Complex.ofReal_one, one_pow, one_smul, focus_iter M j hf]
  exact diag_series (hu.hasSum hx) (hu.hasSum (by rwa [abs_neg]))

#print axioms focus_diag
#print axioms focus_evolve

end QuantumLearning.Control.Spin
