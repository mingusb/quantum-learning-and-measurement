import ResetBridgeFitFinite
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


structure Expectation (L : (α → ℝ) → ℝ) : Prop where
  const : ∀ a, L (fun _ => a) = a
  add : ∀ f g, L (fun a => f a + g a) = L f + L g
  smul : ∀ r f, L (fun a => r * f a) = r * L f
  mono : ∀ {f g}, (∀ a, f a ≤ g a) → L f ≤ L g

omit [Nonempty n] in
theorem Lab.expectation (hp : Lab V R N p) (hx : proc V X) : Expectation (p X) := by
  obtain ⟨ι, _, a, r, hr, he⟩ := hp.finite
  obtain ⟨hn,ht⟩ := hr X hx
  constructor
  · intro c
    rw [he, ← Finset.sum_mul,ht,one_mul]
  · intro f g
    simp only [he, mul_add, Finset.sum_add_distrib]
  · intro c f
    simp only [he, Finset.mul_sum, mul_left_comm c]
  · intro f g h
    rw [he,he]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hn _)

variable {L : (α → ℝ) → ℝ}

lemma Expectation.sub (hL : Expectation L) (f g : α → ℝ) :
    L (fun a => f a - g a) = L f - L g := by
  simpa only [neg_one_mul,sub_eq_add_neg,hL.smul] using
    (hL.add f (fun a => (-1) * g a)).trans (congrArg (L f + ·) (hL.smul (-1) g))

lemma Expectation.bound (hL : Expectation L) {f : α → ℝ} (h : ∀ a, f a ≤ t) :
    L f ≤ t := (hL.mono (g := fun _ => t) h).trans_eq (hL.const _)

lemma Expectation.nonnegative (hL : Expectation L) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ L f := (hL.const 0).symm.le.trans (hL.mono h)

lemma Expectation.const_add (hL : Expectation L) (c : ℝ) (f : α → ℝ) :
    L (fun a => c + f a) = c + L f := by rw [hL.add, hL.const]

lemma Expectation.add_const (hL : Expectation L) (f : α → ℝ) (c : ℝ) :
    L (fun a => f a + c) = L f + c := by rw [hL.add, hL.const]

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.Lab.expectation
