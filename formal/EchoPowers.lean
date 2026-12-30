import EchoProduct

/-!
# Trace overlap of independent copies
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


variable {ι : Type} [Fintype ι] {X Y E F : Mat ι}

theorem copies_trace (m : ℕ) (A : Mat ι) :
    (copies m A).trace = A.trace^m := by
  have he := Fintype.prod_sum (ι := Fin m) (κ := fun _ => ι) (fun _ i => A i i)
  simpa only [Matrix.trace,Matrix.diag_apply,copies_apply,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin] using he.symm

theorem copies_multiply (m : ℕ) (A B : Mat ι) :
    copies m A * copies m B = copies m (A*B) := by
  ext s t
  simp only [Matrix.mul_apply,copies_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin m => ι) (fun j i => A (s j) i * B i (t j))).symm

theorem rp_repeat (m : ℕ) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    rp (copies m X) (copies m Y) = rp X Y ^ m := by
  apply Complex.ofReal_injective
  rw [trace_re_eq (copies_psd m hx) (copies_psd m hy),copies_multiply,copies_trace,
    Complex.ofReal_pow,trace_re_eq hx hy]

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.rp_repeat

