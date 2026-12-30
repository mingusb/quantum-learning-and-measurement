import UnitaryPureVectors
import VectorRead

/-!
# Simultaneous real readout

Real and imaginary coordinates of the estimator vectors give a real
factor of their Gram matrix. Add a vacuum coordinate and rotate by a
real orthogonal matrix whose vacuum column has no zero entries. The
output space is large enough to extend the Gram correspondence from
the physical state space without assuming independence of the estimates.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

open Phase.VectorMemory (basis readBasis read_nonzero read_inner)

abbrev PureOut (h : Type) := Option (h ⊕ h)

variable {h : Type} {r : ℕ}

/-- Use both quadratures to give a real factor of the covariance. -/
def realAxes (v : Ket h) : PureOut h → ℝ
  | none => 0
  | some (Sum.inl i) => (v i).re
  | some (Sum.inr i) => (v i).im

def readKet (x : h → ℝ) : Ket h := WithLp.toLp 2 (fun i => (x i : ℂ))

variable [Fintype h]

lemma realAxes_dot (v w : Ket h) :
    realAxes v ⬝ᵥ realAxes w = (⟪v,w⟫_ℂ).re := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_option,
    Fintype.sum_sum_type, realAxes, zero_mul, zero_add, Complex.re_sum, Pi.star_apply,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma readKet_inner (x y : h → ℝ) :
    ⟪readKet x,readKet y⟫_ℂ = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp [readKet, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

variable [DecidableEq h]

theorem pure_readout {ψ : Ket h} {z : Fin r → Ket h}
    {V : Matrix (Fin r) (Fin r) ℝ} (hn : ‖ψ‖ = 1)
    (hzero : ∀ a, ⟪z a,ψ⟫_ℂ = 0) (hz : ∀ a b, ⟪z a,z b⟫_ℂ = (V a b : ℂ)) :
    ∃ (R : Matrix (PureOut h) h ℂ) (Y : Fin r → PureOut h → ℝ),
      Rᴴ * R = 1 ∧ (∀ y, act R ψ y ≠ 0) ∧
        ∀ a y, act R (z a) y = (Y a y : ℂ) * act R ψ y := by
  have hh : Nonempty h := by
    by_contra he
    have : IsEmpty h := not_nonempty_iff.mp he
    have hψ : ψ = 0 := by ext i; exact isEmptyElim i
    simp [hψ] at hn
  let v : Option (Fin r) → Ket h := fun i => i.elim ψ z
  let b : Option (Fin r) → PureOut h → ℝ :=
    fun i => i.elim (basis none) (fun a => realAxes (z a))
  let c := fun i => readBasis (h ⊕ h) *ᵥ b i
  let w := fun i => readKet (c i)
  have hg (i j : Option (Fin r)) : ⟪v i,v j⟫_ℂ = ⟪w i,w j⟫_ℂ := by
    unfold w c
    rw [readKet_inner, read_inner]
    cases i <;> cases j
    · simp [v, b, inner_self_eq_norm_sq_to_K, hn, basis, dotProduct]
    · rename_i a
      have ho : ⟪ψ,z a⟫_ℂ = 0 := by rw [← inner_conj_symm, hzero, map_zero]
      simp [v, b, ho, basis, dotProduct, realAxes]
    · simp [v, b, hzero, basis, dotProduct, realAxes]
    · simp [v, b, realAxes_dot, hz]
  let e : h ↪ PureOut h :=
    ⟨fun a => some (Sum.inl a),fun _ _ h => Sum.inl.inj (Option.some.inj h)⟩
  obtain ⟨R,hR,hr⟩ := pure_align v w e hg
  have hψ : act R ψ = readKet (c none) := hr none
  have hZ (a : Fin r) : act R (z a) = readKet (c (some a)) := hr (some a)
  have hc (y : PureOut h) : c none y ≠ 0 := read_nonzero Fintype.card_pos y
  refine ⟨R,fun a y => c (some a) y / c none y,hR,?_,?_⟩
  · intro y
    rw [hψ]
    exact Complex.ofReal_ne_zero.mpr (hc y)
  · intro a y
    rw [hψ, hZ]
    change (c (some a) y : ℂ) = ((c (some a) y / c none y : ℝ) : ℂ) * (c none y : ℂ)
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (hc y)]

#print axioms realAxes_dot
#print axioms pure_readout

end Phase.UnitaryMemory
