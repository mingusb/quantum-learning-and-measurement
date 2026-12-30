import ResetBridgeFitAll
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

variable {p j : ℕ} {u : ℝ}


omit [Nonempty n] in
lemma self_retain (hy : proc V Y) (h : ℝ) : Y ∈ retain V h Y := by
  refine ⟨hy,fun q hq => ?_⟩
  rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (sq_nonneg h) (add_nonneg (square_bounds hq hy).1 (sq_nonneg _))

theorem real_only (hv : traceless V) (hp : 0 < dim V) (hn : 0 < N) (hr : 0 < R)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hu : scale (dim V) N ξ ≤ 1/64) :
    ∃ P : Eval n (Model V), Lab V R N P ∧
      ∀ X, proc V X → P X (miss (fun W =>
        jOne V (mid X W.val) (W.val-X) ≤ 80*scale (dim V) N ξ)) ≤ ξ := by
  obtain ⟨j,hj,hj'⟩ := dyadic_scale (scale_pos hp hn hξ) (by linarith)
  obtain ⟨P,hp',he⟩ := real_dyadic hv hp hr hξ hξ' j
  have h : 32768 * price (dim V) (stepSize j) ξ ≤ N := by
    have hc := affordable hn hξ (b:=1) (p:=dim V) (h:=stepSize j)
      (by norm_num) (by simpa using hj)
    rw [Nat.cast_one] at hc
    linarith only [hc,price_nn (dim V) (stepSize j) hξ.le]
  refine ⟨P,hp'.cap ((Nat.floor_mono h).trans_eq (Nat.floor_natCast N)),fun X hx => ?_⟩
  apply hp'.improve hx _ (he X hx)
  intro W hw
  exact (jOne_small hv W.prop (kept hv hx hw) (self_retain W.prop _)).trans (by linarith)

abbrev states (n : Type) [Fintype n] := Testing.State.space n

def stateUses (N : ℕ) (ξ : ℝ) (X Y : Mat n) : Prop :=
  ∀ (L : Set (List ℕ)) (w : ℝ), 0 ≤ w → (∀ l ∈ L, (l.sum:ℝ) ≤ w) →
    distance (states n) L X Y ≤ min 1 (margin (dim (states n)) N ξ w)

theorem state_bound (hx : proc (states n) X) (hy : proc (states n) Y)
    (hξ : 0 < ξ)
    (h : jOne (states n) (mid X Y) (Y-X) ≤ 80*scale (dim (states n)) N ξ) :
    stateUses N ξ X Y := by
  intro L w hw hl
  refine (state_segment hx hy hw hl).trans (min_le_min le_rfl ?_)
  apply Real.sqrt_le_iff.mpr
  rw [margin_sq _ _ hξ hw]
  have hnn : 0 ≤ scale (dim (states n)) N ξ := by unfold scale; positivity
  exact ⟨margin_nonneg _ _ _ _,by linarith [mul_le_mul_of_nonneg_left h hw,mul_nonneg hw hnn]⟩

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.real_only
#print axioms QuantumLearning.Reset.Reuse.Fit.state_bound
