import ResetBridgeCompression

/-!
# Spectral realization of the compressed moment body
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


variable {U G F K T Y Z W : Mat n}


omit [Nonempty n] in
lemma multiplicative_readout (S : Mat n) (hl : Z.IsHermitian) :
    ∃ (H : n → Mat n) (y : n → ℝ), (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = Sᴴ*S ∧
      moment H y = Sᴴ*Z*S ∧ Reset.second H y = (Z*S)ᴴ*(Z*S) := by
  obtain ⟨Q,y,_,hq,he⟩ := real_spectrum hl
  have ht (A : Mat n) : (Qᴴ*S)ᴴ * (Qᴴ*A*Q) * (Qᴴ*S) = Sᴴ*A*S := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc Sᴴ Q,← Matrix.mul_assoc _ Qᴴ S,
      Matrix.mul_assoc Sᴴ _ Qᴴ,restore hq]
  refine ⟨rowEffect (Qᴴ*S),y,rowEffect_psd _,?_,?_,?_⟩
  · rw [rowEffect_sum,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc Q,hq,one_mul]
  · rw [moment,row_moment,← he,ht]
  · have he' : Qᴴ * (Z*Z) * Q = diagonal (fun i => ((y i ^ 2 : ℝ) : ℂ)) := by
      rw [← conj_product hq,he,diagonal_mul_diagonal]
      simp only [Complex.ofReal_mul,sq]
    rw [Reset.second,moment,row_moment,← he',ht,conjTranspose_mul,hl.eq]
    simp only [Matrix.mul_assoc]

omit [Nonempty n] in
lemma schur_readout {S R : Mat n} (hs : S*R = 1)
    (hb : (fromBlocks (Sᴴ*S) (Sᴴ*T) (Sᴴ*T)ᴴ Y).PosSemidef) :
    (Y-Tᴴ*T).PosSemidef := by
  have h := hb.conjTranspose_mul_mul_same (fromRows (-(R*T)) (1 : Mat n))
  rw [Matrix.mul_assoc,fromBlocks_mul_fromRows,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows,conjTranspose_one,one_mul,mul_neg,mul_neg,
    Matrix.mul_assoc Sᴴ,← Matrix.mul_assoc S R,hs,one_mul,
    mul_one,mul_one,neg_add_cancel,mul_zero,zero_add,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc Tᴴ,
    ← Matrix.mul_assoc S R,hs,one_mul,neg_add_eq_sub] at h
  exact h

omit [Nonempty n] in
theorem recover (hf : F.PosDef) (hk : K.IsHermitian)
    (hb : (fromBlocks F (K*U) (K*U)ᴴ Y).PosSemidef) :
    ∃ (H : n → Mat n) (y : n → ℝ), (∀ i, (H i).PosSemidef) ∧
      (∑ i, H i) = F ∧ moment H y = K ∧ (Y-Uᴴ*Reset.second H y*U).PosSemidef := by
  obtain ⟨S,R,hf,hr,hs⟩ := invertible_factor hf
  let Z := Rᴴ*K*R
  have hz : Z.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Z,conjTranspose_mul,hk.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have he : Sᴴ*Z*S = K := by
    unfold Z
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,hr,conjTranspose_one,
      one_mul,Matrix.mul_assoc,hr,mul_one]
  obtain ⟨H,y,hH,ht,hm,hy⟩ := multiplicative_readout S hz
  refine ⟨H,y,hH,ht.trans hf.symm,hm.trans he,?_⟩
  rw [hf,← he,Matrix.mul_assoc Sᴴ Z,Matrix.mul_assoc Sᴴ] at hb
  have h := schur_readout hs hb
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ (Z*S)ᴴ,← hy] at h
  exact h

theorem compact_readout (hx : X = U*Uᴴ) (hk : K ∈ compactReports V X U G) :
    ∃ (H : n → Mat n) (y : n → ℝ), (∀ i, (H i).PosSemidef) ∧
      (∑ i, H i) ∈ regularTests V ∧ moment H y = K ∧ rp X K = 0 ∧
      rp X (Reset.second H y) ≤ 1 := by
  obtain ⟨Q,hq,rfl⟩ := hk
  obtain ⟨F,Z,W,Y,rfl⟩ := choose_blocks Q
  obtain ⟨⟨hb,ht⟩,hf,hh,he,hz⟩ := hq
  change F ∈ regularTests V at hf
  change (complete U G Z).IsHermitian at hh
  change complete U G Z * U = Z at he
  have hw := psd_corner_adj hb
  subst W
  have h : (fromBlocks F (complete U G Z * U) (complete U G Z * U)ᴴ Y).PosSemidef :=
    by rwa [he]
  obtain ⟨H,y,hH,hF,hk,hy⟩ := recover (regular_posDef hf) hh h
  refine ⟨H,y,hH,hF.symm ▸ hf,hk,hz,?_⟩
  have hp := (Complex.nonneg_iff.mp hy.trace_nonneg).1
  rw [trace_sub,Complex.sub_re,trace_mul_cycle] at hp
  rw [trace_fromBlocks,Complex.add_re,(show tester V F from hf.1).trace,Complex.one_re] at ht
  rw [hx,rp]
  linarith only [hp,ht]

end Precision
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Precision.recover
#print axioms QuantumLearning.Reset.Precision.compact_readout
