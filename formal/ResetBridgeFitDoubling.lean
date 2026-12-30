import ResetBridgeFitDyadic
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

variable {α β γ ι : Type} {R N M : ℕ}


lemma doubling_cost (d j : ℕ) (hξ : 0 < ξ) :
    16777216 * ((2^j : ℕ):ℝ) * price d (1/8) (2*ξ/3) +
      1048576 * ((2^(j+1) : ℕ):ℝ) * price d (1/8) (ξ/3) ≤
      16777216 * ((2^(j+1) : ℕ):ℝ) * price d (1/8) ξ := by
  push_cast
  rw [pow_succ]
  unfold price
  field_simp
  nlinarith [show 0 ≤ (2:ℝ)^j * (d:ℝ)^2 by positivity]

theorem phase_dyadic (hv : traceless V) (hp : 0 < dim V)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (j : ℕ) (hr : 2^j ≤ R) :
    ∃ p : Eval n (Model V), Lab V R ⌊16777216 * ((2^j:ℕ):ℝ) * price (dim V) (1/8) ξ⌋₊ p ∧
      ∀ X, proc V X → p X (miss (fun W => Coherent V (2^j) (1/8) X W.val)) ≤ ξ := by
  induction j generalizing ξ with
  | zero =>
    rw [pow_zero] at hr ⊢
    obtain ⟨p,hp',he⟩ := phase_price hv hp (by norm_num : 0 < 1) hr
      (by norm_num : (0:ℝ) < 1/8) le_rfl hξ hξ' (proc_one V)
    exact ⟨p,hp'.cap (Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num)
      (price_nn _ _ hξ.le))),fun X hX => he 1 (by norm_num) X hX (by simp)⟩
  | succ j ih =>
    have hm : (0:ℕ) < 2^(j+1) := by positivity
    have hξ₁ : 0 < 2*ξ/3 := by positivity
    have hξ₂ : 0 < ξ/3 := by positivity
    have hsize : (2:ℕ)^(j+1) = 2 * 2^j := pow_succ' _ _
    obtain ⟨p,hp',he⟩ := ih hξ₁ (by linarith) (by omega)
    choose q hq hq' using fun Y : Model V =>
      phase_price hv hp hm hr (by norm_num : (0:ℝ) < 1/8) le_rfl hξ₂ (by linarith) Y.prop
    refine ⟨_,hp'.combine hq
      (mul_nonneg (by positivity) (price_nn _ _ hξ₁.le))
      (mul_nonneg (by positivity) (price_nn _ _ hξ₂.le))
      (doubling_cost (dim V) j hξ), fun X hx => ?_⟩
    exact (hp'.union hq hx hξ₂.le (he X hx)
      (fun Y hy => hq' Y (2^j) hsize.le X hx (fun _ => hy))).trans_eq (by ring)

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.phase_dyadic
