import GatePairQubit

/-!
# Saturating the one-call bound in a two-dimensional signal plane

The input vector for the second hypothesis uses the component of the
returned vector orthogonal to the first input. A spare unit vector
carries the unused norm when the two possible outputs can be made
orthogonal. This also handles a zero sine and a vanishing branch.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

/-- r scales the component of length sin γ. No normalized vector on
that line is required when it has zero length. -/
theorem coefficients (G : Gram) (γ : Angle) :
    ∃ r d : ℝ, G.t^2 + r^2*γ.s^2 + d^2 = G.b ∧
      Real.sqrt G.a * (G.t*γ.k - r*γ.s^2) = G.cut γ := by
  let z := min (G.t*γ.k) (G.u*γ.s)
  have hz : 0 ≤ z := le_min (mul_nonneg G.ht γ.hk) (mul_nonneg G.hu γ.hs)
  have hz' : z ≤ G.u*γ.s := min_le_right _ _
  let r := z/γ.s^2
  have he : r*γ.s^2 = z := by
    by_cases h : γ.s = 0
    · rw [h,mul_zero] at hz'
      rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact le_antisymm hz hz'
    · exact div_mul_cancel₀ _ (pow_ne_zero 2 h)
  have hr : r*γ.s ≤ G.u := by
    rcases γ.hs.eq_or_lt with h|h
    · rw [← h,mul_zero]; exact G.hu
    · apply (mul_le_mul_iff_left₀ h).mp
      rw [mul_assoc,← sq,he]
      exact hz'
  have hr' : r^2*γ.s^2 ≤ G.u^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (div_nonneg hz (sq_nonneg _)) γ.hs) hr 2
  refine ⟨r,Real.sqrt (G.u^2-r^2*γ.s^2),?_,?_⟩
  · rw [Real.sq_sqrt (sub_nonneg.mpr hr')]
    linarith only [G.components]
  · rw [he,mul_sub,show z = min (G.t*γ.k) (G.u*γ.s) from rfl,
      mul_min_of_nonneg _ _ (Real.sqrt_nonneg _), ← mul_assoc, G.parallel, ← mul_assoc,
      G.normal, ← max_sub_sub_left, sub_self]
    rfl

variable {n : Type} [Fintype n] {γ : Angle}

/-- The first input x and the phase-aligned returned vector y are unit
vectors with inner product cos γ. The spare vector w is orthogonal to both. -/
structure Frame (γ : Angle) (x y w : Ket n) : Prop where
  xx : ⟪x,x⟫_ℂ = 1
  yy : ⟪y,y⟫_ℂ = 1
  ww : ⟪w,w⟫_ℂ = 1
  xy : ⟪x,y⟫_ℂ = ↑γ.k
  xw : ⟪x,w⟫_ℂ = 0
  yw : ⟪y,w⟫_ℂ = 0

variable {x y w : Ket n}

theorem Frame.clipped (h : Frame γ x y w) (G : Gram) :
    ∃ z : Ket n, ⟪z,z⟫_ℂ = ↑G.b ∧ ⟪x,z⟫_ℂ = ↑G.t ∧
      (↑(Real.sqrt G.a) : ℂ)*⟪y,z⟫_ℂ = ↑(G.cut γ) := by
  obtain ⟨r,d,he,hr⟩ := coefficients G γ
  let v := (↑γ.k : ℂ) • x - y
  have hyx : ⟪y,x⟫_ℂ = ↑γ.k := by rw [← inner_conj_symm,h.xy,Complex.conj_ofReal]
  have hxv : ⟪x,v⟫_ℂ = 0 := by
    unfold v; rw [inner_sub_right,inner_smul_right,h.xx,h.xy,mul_one,sub_self]
  have hyv : ⟪y,v⟫_ℂ = -(↑γ.s : ℂ)^2 := by
    unfold v
    rw [inner_sub_right,inner_smul_right,hyx,h.yy,← sq, ← Complex.ofReal_pow,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, Complex.ofReal_inj]
    linarith only [γ.unit]
  have hvv : ⟪v,v⟫_ℂ = (↑γ.s : ℂ)^2 := by
    conv_lhs => lhs; unfold v
    rw [inner_sub_left,inner_smul_left,hxv,hyv,mul_zero,zero_sub,neg_neg]
  have hvw : ⟪v,w⟫_ℂ = 0 := by
    unfold v; rw [inner_sub_left,inner_smul_left,h.xw,h.yw,mul_zero,sub_zero]
  have hvx : ⟪v,x⟫_ℂ = 0 := by rw [← inner_conj_symm,hxv,map_zero]
  have hwx : ⟪w,x⟫_ℂ = 0 := by rw [← inner_conj_symm,h.xw,map_zero]
  have hwv : ⟪w,v⟫_ℂ = 0 := by rw [← inner_conj_symm,hvw,map_zero]
  refine ⟨(↑G.t : ℂ) • x + (↑r : ℂ) • v + (↑d : ℂ) • w,?_,?_,?_⟩
  · simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,h.xx,hxv,h.xw,hvx,hvv,hvw,hwx,hwv,h.ww]
    rw [← he]
    push_cast
    ring
  · simp only [inner_add_right,inner_smul_right,h.xx,hxv,h.xw,mul_one,mul_zero,add_zero]
  · simp only [inner_add_right,inner_smul_right,hyx,hyv,h.yw,mul_zero,add_zero]
    rw [← hr]
    push_cast
    ring

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.coefficients
#print axioms QuantumLearning.GatePair.Frame.clipped
