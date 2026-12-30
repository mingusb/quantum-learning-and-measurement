import StreamVelocity

/-!
# Complex tensor paths and order on independent products

The matrix path used for the contour has entries that are products
of affine complex functions. Tensor monotonicity follows by replacing
one positive factor at a time, leaving every other factor positive.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
    {X Y : ∀ i, Mat (n i)}

/-- Complex derivative of the tensor amplitude at any argument. -/
theorem tensor_deriv (V U : ∀ i, Mat (n i)) (z : ℂ) (x y : ∀ i, n i) :
    HasDerivAt (fun a : ℂ => Stream.tensor (fun i => V i + a • U i) x y)
      (Stream.velocity Finset.univ (fun i => V i + z • U i) U x y) z := by
  have h (i : ι) : HasDerivAt
      (fun a : ℂ => (V i + a • U i) (x i) (y i)) (U i (x i) (y i)) z := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
      ((hasDerivAt_id' z).mul_const (U i (x i) (y i))).const_add (V i (x i) (y i))
  rw [Stream.velocity, Matrix.sum_apply]
  simp only [Stream.slot_apply, mul_comm (U _ _ _), Stream.tensor_apply]
  exact HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h i)

variable [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

theorem tensor_mono (hx : ∀ i, (X i).PosSemidef) (he : ∀ i, X i ≤ Y i) :
    Stream.tensor X ≤ Stream.tensor Y := by
  let P (s : Finset ι) := fun i => if i ∈ s then Y i else X i
  have hp (s : Finset ι) (i : ι) : (P s i).PosSemidef := by
    unfold P
    split
    · exact Matrix.nonneg_iff_posSemidef.mp ((hx i).nonneg.trans (he i))
    · exact hx i
  have h (s : Finset ι) : Stream.tensor X ≤ Stream.tensor (P s) := by
    induction s using Finset.induction_on with
    | empty => simp [P]
    | @insert i s hi ih =>
      have hy : P (insert i s) = Function.update (P s) i (Y i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [P]
        · simp [P, hj]
      have hX : Function.update (P s) i (X i) = P s := by
        have h : X i = P s i := by simp [P, hi]
        rw [h, Function.update_eq_self]
      have hd := Stream.slot_psd (hp s) (Matrix.le_iff.mp (he i))
      rw [Stream.slot_sub, Stream.slot, Stream.slot, ← hy, hX] at hd
      exact ih.trans (Matrix.le_iff.mpr hd)
  simpa [P] using h Finset.univ

/-- Tensor the deterministic majorants and pair with any positive word
total. No separate normalization of that word is needed. -/
theorem tensor_bound {T : Mat (∀ i, n i)} (ht : T.PosSemidef) (a : ι → ℝ)
    (hx : ∀ i, (X i).PosSemidef) (he : ∀ i, (a i • Y i - X i).PosSemidef) :
    rp T (Stream.tensor X) ≤ rp T (Stream.tensor Y) * ∏ i, a i := by
  have h := tensor_mono (Y := fun i => a i • Y i) hx (fun i => Matrix.le_iff.mpr (he i))
  have h' := rp_nonneg ht (Matrix.le_iff.mp h)
  rwa [Stream.tensor_smul, rp_sub, rp_smul, mul_comm, sub_nonneg] at h'

end QuantumLearning.WordFamily

#print axioms QuantumLearning.WordFamily.tensor_deriv
#print axioms QuantumLearning.WordFamily.tensor_mono
#print axioms QuantumLearning.WordFamily.tensor_bound
