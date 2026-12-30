import WordArmsDilution

/-!
# The direct sum of amplitudes

Each word contributes a matrix, with dimensions allowed to vary across
words. Recording its entries in an ordinary Euclidean space exhibits
the squared norm as a sum of traces. Differentiation commutes with this
construction and with left multiplication by fixed matrices.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily

variable {Ω : Type} {m : Ω → Type}

/-- The direct sum of the Frobenius spaces of the words. -/
abbrev Space (m : Ω → Type) := EuclideanSpace ℂ (Σ w, m w × m w)

def pack (A : ∀ w, Mat (m w)) : Space m :=
  WithLp.toLp 2 (fun b => A b.1 b.2.1 b.2.2)

variable [Fintype Ω] [∀ w, Fintype (m w)]

theorem pack_norm (A : ∀ w, Mat (m w)) :
    ‖pack A‖^2 = ∑ w, (A w * (A w)ᴴ).trace.re := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [pack, WithLp.ofLp_toLp, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_sum,
    Complex.ofReal_re]

theorem pack_weight {T B : ∀ w, Mat (m w)} (h : ∀ w, (B w)ᴴ * B w = T w)
    (A : ∀ w, Mat (m w)) :
    ‖pack (fun w => B w * A w)‖^2 = ∑ w, rp (T w) (A w * (A w)ᴴ) := by
  rw [pack_norm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
    h, rp, Matrix.mul_assoc]

omit [Fintype Ω] in
/-- A positive word total, including a zero total, admits a left factor. -/
theorem factors {T : ∀ w, Mat (m w)} [∀ w, DecidableEq (m w)]
    (ht : ∀ w, (T w).PosSemidef) :
    ∃ B : ∀ w, Mat (m w), ∀ w, (B w)ᴴ * B w = T w := by
  refine ⟨fun w => CFC.sqrt (T w),fun w => ?_⟩
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (T w))).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ (ht w).nonneg

theorem pack_deriv {A : ℂ → ∀ w, Mat (m w)} {A' : ∀ w, Mat (m w)} {z : ℂ}
    (h : ∀ w i j, HasDerivAt (fun x => A x w i j) (A' w i j) z)
    (B : ∀ w, Mat (m w)) :
    HasDerivAt (fun x => pack fun w => B w * A x w) (pack fun w => B w * A' w) z := by
  let E := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Σ w, m w × m w => ℂ)).symm
  have hh : HasDerivAt
      (fun x (b : Σ w, m w × m w) => (B b.1 * A x b.1) b.2.1 b.2.2)
      (fun b => (B b.1 * A' b.1) b.2.1 b.2.2) z := by
    apply hasDerivAt_pi.mpr
    rintro ⟨w,i,j⟩
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (h w k j).const_mul (B w i k)
  exact E.hasFDerivAt.comp_hasDerivAt z hh

end QuantumLearning.WordFamily

#print axioms QuantumLearning.WordFamily.pack_norm
#print axioms QuantumLearning.WordFamily.pack_weight
#print axioms QuantumLearning.WordFamily.factors
#print axioms QuantumLearning.WordFamily.pack_deriv
