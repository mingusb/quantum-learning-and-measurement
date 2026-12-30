import WordBinaryUpper

/-!
# The enlarged joint allowance on a list
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open _root_.Phase.Stream

variable {ι : Type} [Fintype ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Spaces n} {X Y Z : ∀ i, Mat (n i)} {κ : ℝ} {w : ℂ}

def allowance (X Y Z : ∀ i, Mat (n i)) : ℝ :=
  7/16 + ∑ i, (1 - rp (mid (X i) (Y i)) (Z i))

lemma allowance_pos (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hz : ∀ i, cross (V i) (Z i)) : 0 < allowance X Y Z :=
  add_pos_of_pos_of_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => (hz i).loss_nonneg ((hx i).mid (hy i)))

def Within (V : Spaces n) (X Y : ∀ i, Mat (n i)) (κ : ℝ) : Prop :=
  ∀ Z, (∀ i, cross (V i) (Z i)) → ‖binaryContrast X Y Z‖ ≤ κ * allowance X Y Z

/- The perturbation stays inside a single joint charge budget. The complex
direction w is the same at every site. -/
omit [∀ i, DecidableEq (n i)] in
theorem line_bound (hκ : 0 < κ) (hw : ‖w‖ ≤ 1)
    (hs : ‖binaryContrast X Y Z‖ ≤ κ * allowance X Y Z) :
    ∑ i, (rp (line (X i) (Y i) κ w) (Z i) - 1) ≤ 7/16 := by
  have he : ∑ i, (rp (line (X i) (Y i) κ w) (Z i) - 1) =
      (w / κ * binaryContrast X Y Z).re - ∑ i, (1 - rp (mid (X i) (Y i)) (Z i)) := by
    rw [binaryContrast, Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [rp, trace_line, Complex.add_re, rp, mid_trace, sub_mul, trace_sub]
    ring
  have hn : (w / κ * binaryContrast X Y Z).re ≤ ‖binaryContrast X Y Z‖ / κ := by
    apply le_trans (Complex.re_le_norm _)
    rw [norm_mul, norm_div, Complex.norm_of_nonneg hκ.le, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hw) hκ.le
  have hb : ‖binaryContrast X Y Z‖ / κ ≤ allowance X Y Z := by
    rw [div_le_iff₀ hκ, mul_comm]
    exact hs
  rw [he, sub_le_iff_le_add]
  exact hn.trans hb

variable [∀ i, Nonempty (n i)]

/-- Individual maxima can be realized simultaneously. -/
theorem support_bound (hv : ∀ i, traceless (V i))
    (hκ : 0 < κ)
    (hs : Within V X Y κ) (hw : ‖w‖ ≤ 1) :
    ∑ i, (support (V i) (line (X i) (Y i) κ w) - 1) ≤ 7/16 := by
  let L := fun i => line (X i) (Y i) κ w
  have hmax (i : ι) : ∃ Z, cross (V i) Z ∧ rp (L i) Z = support (V i) (L i) :=
    (support_duality (hv i) (L i)).1.1
  choose Z hz he using hmax
  change ∑ i, (support (V i) (L i) - 1) ≤ _
  simp_rw [← he]
  exact line_bound hκ hw (hs Z hz)

#print axioms allowance_pos
#print axioms line_bound
#print axioms support_bound
end QuantumLearning.Fifth
