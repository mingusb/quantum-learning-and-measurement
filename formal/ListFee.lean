import ListMenu
import PaperAuditFifthTarget

/-! # Directed scores at the denominator 7/16
The weighted-sum routine sees only the same individual slot domains as
the earlier binary search. Its factor multiplies 7/16 on the output side.
-/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Phase WordBinary WordFamily WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


section
variable {ι : Type} [Fintype ι] {n : ι → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y Z : ∀ i, Mat (n i)} {α : ℝ}

def fee (α : ℝ) (X Y Z : ∀ i, Mat (n i)) :=
  α * (7/16) + ∑ i, (1 - rp (mid (X i) (Y i)) (Z i))

theorem fee_pos (hα : 0 < α) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hz : ∀ i, cross (V i) (Z i)) :
    0 < fee α X Y Z :=
  add_pos_of_pos_of_nonneg (mul_pos hα (by norm_num))
    (Finset.sum_nonneg fun i _ => (hz i).loss_nonneg ((hx i).mid (hy i)))

omit [∀ i, DecidableEq (n i)] in
lemma full (X Y Z : ∀ i, Mat (n i)) : fee 1 X Y Z = allowance X Y Z := by
  rw [fee,one_mul,allowance]
end

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y : ∀ i, Mat (n i)} {α : ℝ} {k m l : ℕ}

variable (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i))

def menu (j : Fin 32) : Menu (fun i => Mat (n i)) where
  K i := {Z | cross (S i) Z}
  x i Z := (16 / 7:ℝ) * (root32 j * ((Y i - X i) * Z).trace).re
  c i Z := (16 / 7:ℝ) * (1 - rp (mid (X i) (Y i)) Z)
  bounds i Z hz := by
    change cross _ _ at hz
    have h := (hx i).mid (hy i)
    have ht := (Complex.abs_re_le_norm _).trans (hz.disk h)
    apply Set.mem_Icc.mpr
    unfold rp
    constructor <;> linarith [abs_le.mp ht]
  idle i := by
    have h := uniform_tester (hv i)
    exact ⟨_, h.cross_self, by rw [sub_mul, trace_sub, h.2 _ (hy i), h.2 _ (hx i)]; simp,
      by rw [h.rp_eq ((hx i).mid (hy i))]; ring⟩

theorem available (j : Fin 32) : Nonempty (Local (menu hv hx hy j)) := by
  apply Menu.attain
  · exact fun i => cross_compact (S i)
  · intro i
    exact continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.mul (continuous_trace_mul (Y i - X i))))
  · exact fun i => continuous_const.mul (continuous_const.sub (continuous_rp _))

theorem ratio_eq (j : Fin 32) (I : Finset ι) (Z : ∀ i : I, Mat (n i)) (α : ℝ) :
    value (menu hv hx hy j) α I Z =
    (root32 j * Stream.binaryContrast (onWord I X) (onWord I Y) Z).re /
        fee α (onWord I X) (onWord I Y) Z := by
  simp only [value, menu, fee, Stream.binaryContrast, onWord, Finset.mul_sum, Complex.re_sum]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  set y := ∑ i : I, (1 - rp (mid (X i) (Y i)) (Z i))
  rw [show α + 16/7 * y = 16/7 * (α * (7/16) + y) by ring,
    mul_div_mul_left _ _ (by norm_num)]

end QuantumLearning.FifthSearch

#print axioms QuantumLearning.FifthSearch.fee_pos
#print axioms QuantumLearning.FifthSearch.full
#print axioms QuantumLearning.FifthSearch.available
#print axioms QuantumLearning.FifthSearch.ratio_eq
