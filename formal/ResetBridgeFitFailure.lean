import ResetBridgeFitExpectation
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

variable {p : Eval n α} {q : α → Eval n β}


open scoped Classical

def miss (G : α → Prop) (a : α) : ℝ := if G a then 0 else 1

lemma miss_nonneg (G : α → Prop) (a : α) : 0 ≤ miss G a := by
  unfold miss; split <;> norm_num

lemma miss_le (G : α → Prop) (a : α) : miss G a ≤ 1 := by
  unfold miss; split <;> norm_num

lemma miss_mono {G G' : α → Prop} (h : ∀ a, G a → G' a) (a : α) :
    miss G' a ≤ miss G a := by
  by_cases ha : G a
  · rw [miss,miss,ite_eq_left ha,ite_eq_left (h a ha)]
  · exact (miss_le _ _).trans_eq (by simp [miss,ha])

lemma miss_refl {G : α → Prop} {a : α} (h : G a) : miss G a = 0 := ite_eq_left h

variable {L : (α → ℝ) → ℝ} {G : α → Prop} {F : β → Prop}

theorem Expectation.markov (hL : Expectation L) {g : α → ℝ}
    (hn : ∀ a, 0 ≤ g a) (ht : 0 < t) (h : ∀ a, g a ≤ t → G a)
    (he : L g ≤ t*ξ) : L (miss G) ≤ ξ := by
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [← hL.smul]
  refine (hL.mono ?_).trans he
  intro a
  by_cases ha : g a ≤ t
  · rw [miss_refl (h a ha),mul_zero]
    exact hn _
  exact (mul_le_of_le_one_right ht.le (miss_le _ _)).trans (not_le.mp ha).le

omit [Nonempty n] in
theorem Lab.union (hp : Lab V R N p) (hq : ∀ a, Lab V R M (q a)) (hx : proc V X)
    (he : 0 ≤ η) (h₁ : p X (miss G) ≤ ξ) (h₂ : ∀ a, G a → q a X (miss F) ≤ η) :
    bind p q X (miss F) ≤ ξ + η := by
  have h := hp.expectation hx
  have hbound (a) : q a X (miss F) ≤ miss G a + η := by
    by_cases ha : G a
    · rw [miss_refl ha,zero_add]
      exact h₂ a ha
    rw [miss, ite_eq_right ha]
    exact (((hq a).expectation hx).bound (miss_le _)).trans (le_add_of_nonneg_right he)
  exact (h.mono hbound).trans ((h.add_const _ _).le.trans (add_le_add h₁ le_rfl))

omit [Nonempty n] in
theorem Lab.improve {G' : α → Prop} (hp : Lab V R N p) (hx : proc V X)
    (h : ∀ a, G a → G' a) (he : p X (miss G) ≤ ξ) : p X (miss G') ≤ ξ :=
  ((hp.expectation hx).mono (miss_mono h)).trans he

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.Expectation.markov
#print axioms QuantumLearning.Reset.Reuse.Fit.Lab.union
