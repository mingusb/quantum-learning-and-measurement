import ResetBridgeFitAccuracy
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


def multiplier (ξ : ℝ) := √(107374182400 / ξ)
def margin (p N : ℕ) (ξ w : ℝ) := multiplier ξ * p * √(w/N)

def allUses (V : Submodule ℝ (Mat n)) (N R : ℕ) (ξ : ℝ) (X Y : Mat n) : Prop :=
  ∀ (L : Set (List ℕ)) (w : ℝ), 0 ≤ w → Paths R L w →
    distance V L X Y ≤ min 1 (margin (dim V) N ξ w)

lemma margin_nonneg (p N : ℕ) (ξ w : ℝ) : 0 ≤ margin p N ξ w := by
  unfold margin multiplier; positivity

lemma margin_sq (p N : ℕ) (hξ : 0 < ξ) (hw : 0 ≤ w) :
    margin p N ξ w ^ 2 = 800 * w * scale p N ξ := by
  unfold margin multiplier scale
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  ring

lemma margin_large (hξ : 0 < ξ) (hw : 0 ≤ w) (hl : 1 ≤ 800*w*scale p N ξ) :
    1 ≤ margin p N ξ w :=
  (sq_le_sq₀ zero_le_one (margin_nonneg _ _ _ _)).mp (by rw [one_pow,margin_sq _ _ hξ hw]; exact hl)

lemma no_use {L : Set (List ℕ)} (hr : 0 < R) (hl : Paths R L w) (hw : w < 1) :
    Paths R L 0 := by
  intro l h
  have hu : l.sum < 1 := by exact_mod_cast (hl.permits h).trans_lt hw
  have he : ∀ i ∈ l, i ≤ R := fun i hi => (member_le hi).trans (by omega)
  refine ⟨(hl _ h).1, ?_⟩
  rw [weight_short hr he]
  simp [show l.sum = 0 by omega]

theorem trivial_bound (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hr : 0 < R) (hξ : 0 < ξ) (hs : 1/64 < scale (dim V) N ξ) :
    allUses V N R ξ X Y := by
  intro L w hw hl
  have h1 := (distance_range hx hy L).2
  refine le_min h1 ?_
  rcases lt_or_ge w 1 with h|h
  · have he := segment hv hx hy hr (w := 0) le_rfl (no_use hr hl h)
    exact (show distance V L X Y ≤ 0 by simpa using he).trans (margin_nonneg _ _ _ _)
  exact h1.trans (margin_large hξ hw (by
    nlinarith [mul_le_mul_of_nonneg_left hs.le hw]))

omit [Nonempty n] in
theorem constant_bound (hd : dim V = 0) (hx : proc V X) (hy : proc V Y) (N R : ℕ) (ξ : ℝ) :
    allUses V N R ξ X Y := by
  have he := constant hd hx hy
  subst Y
  intro L w _ _
  have hn := le_min zero_le_one (margin_nonneg (dim V) N ξ w)
  apply Real.sSup_le _ hn
  rintro _ ⟨_,_,_,_,_,_,rfl⟩
  simpa using hn

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.trivial_bound
#print axioms QuantumLearning.Reset.Reuse.Fit.constant_bound
