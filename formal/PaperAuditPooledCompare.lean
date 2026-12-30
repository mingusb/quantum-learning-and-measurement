import PaperAuditPooledProjection

/-!
# Completing a square for the charge of a query
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {Z : Type} [Fintype Z] {P Q : Mat Z} {α u s t : ℝ}
variable [DecidableEq Z]

lemma rank_bound (hp : Projector P) {A B : Mat Z} (ha : A.PosSemidef)
    {d f k : ℝ}
    (he : A * B = d • (1:Mat Z)) (hf : P * B * P = f • P)
    (hu : 0 ≤ u) (hk : k*d = u) (hle : k*f ≤ 1) : u • P ≤ A := by
  let L := 1 - k • (B * P)
  have hl : A * L = A - u • P := by
    unfold L
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,
      he,Matrix.smul_mul,Matrix.one_mul,smul_smul,hk]
  have hm : Lᴴ * A = A - u • P := by
    have h := congrArg Matrix.conjTranspose hl
    have hr : (A - u • P)ᴴ = A - u • P := by
      rw [conjTranspose_sub,ha.isHermitian.eq,conjTranspose_smul,star_trivial,hp.herm]
    rwa [conjTranspose_mul,ha.isHermitian.eq,hr] at h
  have hn : Lᴴ * A * L + (u*(1-k*f)) • P = A - u • P := by
    rw [hm,Matrix.sub_mul,hl,Matrix.smul_mul]
    have hpl : P * L = (1-k*f) • P := by
      unfold L
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,hf,
        smul_smul,sub_smul,one_smul]
    rw [hpl,smul_smul,sub_add_cancel]
  rw [Matrix.le_iff,← hn]
  exact (ha.conjTranspose_mul_mul_same L).add (hp.psd.smul (mul_nonneg hu
    (sub_nonneg.mpr hle)))

/-- Exact scalar test for the projection inequality used both for
calling a device and for stopping. No floating point decision. -/
def Check (α u s t : ℝ) : Prop :=
  0 ≤ u ∧ 0 < s ∧ 0 < s+t ∧ u*(s+(1-α)*t) ≤ s*(s+t)

theorem compare (hp : Projector P) (hq : Projector Q) (ha : P*Q*P = α • P)
    (h : Check α u s t) :
    u • P ≤ price s t Q := by
  obtain ⟨hu,hs,ht,hw⟩ := h
  have hd := mul_pos hs ht
  apply rank_bound hp (hq.price_psd hs.le ht.le) (hq.product s t) (sandwich hp ha s t)
    hu (k := u/(s*(s+t))) (div_mul_cancel₀ _ hd.ne')
  rw [div_mul_eq_mul_div,div_le_one hd]
  exact hw

#print axioms rank_bound
#print axioms compare
end QuantumLearning.GateTetra.Pooled
