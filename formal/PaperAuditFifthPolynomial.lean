import PaperAuditFifthDisk
import PaperAuditFifthSchwarz

/-!
# A nonlinear inequality for the physical binary advantage
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open WordFamily

variable {ι Ω : Type} {n : ι → Type} [Fintype Ω] [∀ i, Fintype (n i)]
  [DecidableEq ι] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n} {X Y : ∀ i, Mat (n i)} {κ : ℝ}
  {H : ∀ w, Bool → Mat (Row n (slots w))}

private theorem focal (h : Test slots S H) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i)) (hk : 0 < κ) (z : ℂ) :
    let A := outcome slots H X Y κ true
    let B := outcome slots H X Y κ false
    (A - B).eval z + 1 = 2 * A.eval z ∧ (A - B).eval z - 1 = -(2 * B.eval z) := by
  have hs := congrArg (Polynomial.eval z) (outcome_sum h hx hy hk)
  rw [Polynomial.eval_add, Polynomial.eval_one] at hs
  dsimp only
  rw [Polynomial.eval_sub, ← hs]
  constructor <;> ring

variable [∀ i, Nonempty (n i)]

theorem output_disk (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hk : 0 < κ) (hm : ∀ w, Within (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y) κ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(outcome slots H X Y κ true).eval z‖ + ‖(outcome slots H X Y κ false).eval z‖ ≤ Real.sqrt (12/5) := by
  rw [WordBinary.outcome_eval, WordBinary.outcome_eval]
  apply le_trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  have hh := enlarged_disk h hv hk hm hz.le
  simp only [Fintype.sum_bool, Finset.sum_add_distrib] at hh
  exact hh.trans exp_budget

theorem output_ellipse (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i))
    (hk : 0 < κ) (hm : ∀ w, Within (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y) κ) (z : ℂ) (hz : ‖z‖ < 1) :
    let P := outcome slots H X Y κ true - outcome slots H X Y κ false
    ‖P.eval z + 1‖ + ‖P.eval z - 1‖ ≤ 2 * Real.sqrt (12/5) := by
  obtain ⟨e, f⟩ := focal h hx hy hk z
  dsimp only
  rw [e, f, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, ← mul_add]
  exact mul_le_mul_of_nonneg_left (output_disk h hv hk hm hz) (by norm_num)

theorem test_upper (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i))
    (hk : 0 < κ) (hm : ∀ w, Within (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y) κ) :
    |accept slots H Y - accept slots H X| *
      (1 - |accept slots H Y - accept slots H X| ^ 2 / 18) ≤ 271/400 * κ := by
  let P := outcome slots H X Y κ true - outcome slots H X Y κ false
  have he (z : ℂ) : P.eval z = 2 * (outcome slots H X Y κ true).eval z - 1 :=
    eq_sub_of_add_eq (focal h hx hy hk z).1
  obtain ⟨h₀,h₁⟩ := endpoints h hx hy hk
  have hid : ‖(P.eval ((κ : ℂ) / 2) - P.eval (-((κ : ℂ) / 2))) / 2‖ =
      |accept slots H Y - accept slots H X| := by
    rw [he, he, h₀, h₁]
    rw [show (2 * (accept slots H Y : ℂ) - 1 - (2 * (accept slots H X : ℂ) - 1)) / 2 =
      ((accept slots H Y - accept slots H X : ℝ) : ℂ) by rw [Complex.ofReal_sub]; ring,
      Complex.norm_real, Real.norm_eq_abs]
  have hp := signed_bound _ P.differentiable (output_ellipse h hv hx hy hk hm) κ hk.le
  rw [hid] at hp
  exact hp (advantage_le_one h hx hy)

#print axioms output_disk
#print axioms output_ellipse
#print axioms test_upper
end QuantumLearning.Fifth
