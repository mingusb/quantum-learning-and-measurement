import LearnBridgeSpinContinuity

/-!
# Complete suppression during a gap and exact signed pulse readout
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

def quiet : ℝ → ℝ := fun _ => 0

theorem quiet_envelope : Envelope quiet :=
  ⟨measurable_const, fun _ => by simp [quiet]⟩

omit [CompleteSpace E] in
theorem value_zero (u : ℕ → Op E) : value u 0 = u 0 := by
  rw [value, tsum_eq_single 0]
  · simp
  intro n hn
  simp [zero_pow hn]

theorem quiet_identity (M : Bath E a) (hl : l ≤ r) :
    channel (focus M 0 quiet) l r = 1 := by
  have hh := focus_evolve M 0 quiet_envelope hl (x := 0) (by simp)
  rw [value_zero, neg_zero, value_zero, terms, iter_zero, diag_one] at hh
  rw [show modulate 0 quiet = quiet by funext t; simp [quiet, modulate]] at hh
  rw [channel, hh]
  apply ContinuousLinearMap.ext
  intro D
  rw [toEffect_apply,star_one,one_mul,mul_one]
  rfl

theorem quiet_discard (M : Bath E a) (hl : l ≤ r) (D : Op E) :
    discard (channel (focus M 0 quiet) l r) D = D := by
  rw [quiet_identity M hl]
  apply ContinuousLinearMap.ext
  intro v
  rw [discard, pull_apply, prepZ_adjoint]
  rfl

theorem signed_focus (M : Bath E a) (j : Fin 3) (hf : Envelope f) (hl : l ≤ r) (hx : |x| ≤ 1)
    (s : Bool) (D : Op E) :
    signed s (channel (focus M j (modulate x f)) l r)
      (channel (focus M j (modulate (-x) f)) l r) D =
      value (selected s (terms (generator M j f) l r)) x D := by
  rw [channel, channel, focus_evolve M j hf hl hx,
    focus_evolve M j hf hl (by rwa [abs_neg] : |-x| ≤ 1), neg_neg]
  exact signed_diag s ((generator_limited M j hf).controlled ContinuousLinearMap.norm_id_le hl)
    hx D

#print axioms quiet_discard
#print axioms signed_focus

end QuantumLearning.Control.Spin
