import ResetBridgeBalls

/-!
# One tester for two independently witnessed polar constraints
-/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

variable {n : Type} [Fintype n] [DecidableEq n]
variable {V : Submodule ℝ (Mat n)} {F K G Y C D : Mat n}
variable {a b s t : ℝ} {M : ℕ}

lemma rescale_moment (h : (fromBlocks F K K Y).PosSemidef) (s : ℝ) (ht : 0 < t) :
    (fromBlocks (t • F) (s • K) (s • K) ((s^2/t) • Y)).PosSemidef := by
  have hp := (h.mul_mul_conjTranspose_same
    (fromBlocks (t • (1 : Mat n)) (0 : Mat n) (0 : Mat n) (s • (1 : Mat n)))).smul
    (inv_nonneg.mpr ht.le)
  simp only [fromBlocks_conjTranspose,conjTranspose_smul,star_trivial,conjTranspose_one,
    conjTranspose_zero,fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    zero_mul,mul_zero,zero_add,add_zero,fromBlocks_smul,smul_smul] at hp
  convert hp using 1
  simp only [fromBlocks_inj]
  refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> field_simp

theorem common_program (h : K ∈ infoBall V C a) (h' : K ∈ residualBall V b)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (ht : 0 < 1-s*b)
    (hc : (s^2/(1-s*b))*a^2 ≤ 1/M) : program V C M (s • K) := by
  obtain ⟨F,Y,hf,hp,hy⟩ := h
  obtain ⟨G,hg,h₁,h₂⟩ := h'
  refine ⟨_,(s^2/(1-s*b)) • Y,hf.mix hg ht.le (mul_nonneg hs hb) (by ring),?_,?_,?_,?_⟩
  · convert (hf.1.smul ht.le).add (h₁.smul hs) using 1
    module
  · convert (hf.1.smul ht.le).add (h₂.smul hs) using 1
    module
  · simpa only [fromBlocks_add,add_zero] using (rescale_moment hp s ht).add
      (block_diag_psd (hg.1.smul (mul_nonneg hs hb)) PosSemidef.zero)
  · rw [rp_smul]
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans hc

def infoScale (M : ℕ) : ℝ := infoWeight * Real.sqrt M
def residualScale (M : ℕ) : ℝ := defectWeight * M

lemma infoScale_pos (hm : 0 < M) : 0 < infoScale M :=
  mul_pos infoWeight_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))

lemma residualScale_pos (hm : 0 < M) : 0 < residualScale M :=
  mul_pos (zero_lt_one.trans defectWeight_gt) (Nat.cast_pos.mpr hm)

theorem intersection_program (hm : 0 < M) (h : K ∈ infoBall V C (infoScale M))
    (h' : K ∈ residualBall V (residualScale M)) :
    program V C M (((109/20 : ℝ)*M)⁻¹ • K) := by
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have h1 : 0 < 1-defectWeight/(109/20) := by
    linarith only [mixed_budget,pow_pos (div_pos infoWeight_pos (by norm_num : (0:ℝ)<109/20)) 2]
  have h2 : ((109/20 : ℝ)*M)⁻¹ * residualScale M = defectWeight/(109/20) := by
    unfold residualScale
    field_simp
  apply common_program h h' (by positivity) (residualScale_pos hm).le (by rwa [h2])
  rw [h2,infoScale,mul_pow,Real.sq_sqrt hp.le,div_mul_eq_mul_div,
    div_le_div_iff₀ h1 hp,one_mul]
  have he : (((109/20 : ℝ)*M)⁻¹)^2 * (infoWeight^2*M)*M = (infoWeight/(109/20))^2 := by
    field_simp
  rw [he]
  linarith only [mixed_budget]

variable [Nonempty n]

theorem polar_decomposition (hv : traceless V) (hc : C.PosSemidef)
    (hd : D.IsHermitian) (hm : 0 < M) :
    ∃ E R : Mat n, E.IsHermitian ∧ R.IsHermitian ∧ D = E+R ∧
      ∀ K ∈ infoBall V C (infoScale M), K.IsHermitian →
        rp E K + residualScale M * support V R ≤ 109/20 * reportValue V C D M := by
  have hr := residualScale_pos hm
  have hh (K : Mat n) (hk : K ∈ infoBall V C (infoScale M))
      (hk' : K ∈ residualBall V (residualScale M)) :
      rp D K ≤ 109/20 * reportValue V C D M := by
    have h := (cap_program hv hc D M).2 ⟨_,intersection_program hm hk hk',rfl⟩
    have hp : 0 < (109/20 : ℝ)*M := by positivity
    have h1 := (le_abs_self _).trans h
    rw [rp_smul,inv_mul_le_iff₀ hp] at h1
    rw [reportValue,← mul_assoc]
    exact h1
  obtain ⟨E,R,hE,hR,hD,h⟩ := support_split hd (info_convex _ _ _) (residual_convex _ _)
    (info_zero hv _ _) (residual_zero hv hr.le) (residual_absorbs hv hr) hh
  obtain ⟨L,hl,hl',he⟩ := residual_attain hv hR hr.le
  exact ⟨E,R,hE,hR,hD,fun K hk ha => by rw [← he]; exact h K hk ha L hl hl'⟩

end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.intersection_program
#print axioms QuantumLearning.Reset.polar_decomposition
