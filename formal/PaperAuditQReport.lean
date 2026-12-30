import ResetBridgeSpectral
import FisherProduct

/-!
# The one-copy Fisher program at a fixed, possibly singular, total effect

Supplement, passage 15. The real reports here can be arbitrarily large.
I keep the total effect and the first moment fixed when minimizing the second.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology QuantumLearning.Reset

noncomputable section
namespace QuantumLearning.PaperAuditQ

variable {n : Type} [Fintype n] [DecidableEq n] {F K Y S L : Mat n}

/-- All factorizations of the first moment give the same Schur minimum. -/
theorem second_minimal {A : Mat n} (h : (fromBlocks F K K Y).PosSemidef)
    (ha : A * F = K) : A * F * Aᴴ ≤ Y := by
  obtain ⟨_,hp⟩ := moment_swap h
  obtain ⟨B,hb,hy⟩ := supported_schur hp
  have e : F * Aᴴ = F * Bᴴ := by
    have he := congrArg Matrix.conjTranspose (ha.trans hb.symm)
    rwa [conjTranspose_mul, conjTranspose_mul, (psd_corner_left h).isHermitian.eq] at he
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, ha, ← hb, Matrix.le_iff]
  exact hy

/-- A Hermitian observable representing K on the support of F. -/
theorem support_observable (h : (fromBlocks F K K Y).PosSemidef) :
    ∃ L : Mat n, L.IsHermitian ∧ K = CFC.sqrt F * L * CFC.sqrt F ∧
      ∀ Y' : Mat n, (fromBlocks F K K Y').PosSemidef →
        CFC.sqrt F * (L*L) * CFC.sqrt F ≤ Y' := by
  let S := CFC.sqrt F
  have hs : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)).isHermitian
  have hf : S * S = F := CFC.sqrt_mul_sqrt_self _ (psd_corner_left h).nonneg
  obtain ⟨G,hg,hc,hg'⟩ := commuting_inverse hs
  obtain ⟨hk,hp⟩ := moment_swap h
  obtain ⟨A,ha,_⟩ := supported_schur hp
  let L := G * K * G
  have hl : L.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [L,conjTranspose_mul,hg.eq,hk.eq,Matrix.mul_assoc]
  have hkg : K * G = A * S := by
    rw [← ha, ← hf, Matrix.mul_assoc, Matrix.mul_assoc, hc, ← Matrix.mul_assoc S, hg']
  have hsg : S * G * K = K := by
    have he : K * G * S = K := by rw [hkg,Matrix.mul_assoc,hf,ha]
    have ht := congrArg Matrix.conjTranspose he
    rwa [conjTranspose_mul,conjTranspose_mul,hs.eq,hg.eq,hk.eq,← Matrix.mul_assoc] at ht
  have hsl : S * L = A * S := by
    unfold L
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hsg,hkg]
  have hls : L * S = S * Aᴴ := by
    have he := congrArg Matrix.conjTranspose hsl
    rwa [conjTranspose_mul S L,conjTranspose_mul A S,hs.eq,hl.eq] at he
  refine ⟨L,hl,?_,?_⟩
  · change K = S * L * S
    rw [hsl, Matrix.mul_assoc, hf, ha]
  · intro Y' hy
    change S * (L*L) * S ≤ Y'
    rw [← Matrix.mul_assoc, hsl, Matrix.mul_assoc (A*S), hls, ← Matrix.mul_assoc,
      Matrix.mul_assoc A S S,hf]
    exact second_minimal hy ha

/-- Measure the observable L. The two moments are exact, regardless of its norm. -/
theorem observable_report (S : Mat n) (hl : L.IsHermitian) :
    ∃ (H : n → Mat n) (f : n → ℝ), (∀ i, (H i).PosSemidef) ∧
      (∑ i, H i) = Sᴴ * S ∧ (∑ i, f i • H i) = Sᴴ * L * S ∧
      (∑ i, (f i)^2 • H i) = Sᴴ * (L * L) * S := by
  obtain ⟨Q,f,_,hq,he⟩ := real_spectrum hl
  have ht (A : Mat n) : (Qᴴ*S)ᴴ * (Qᴴ*A*Q) * (Qᴴ*S) = Sᴴ*A*S := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc Sᴴ Q,← Matrix.mul_assoc _ Qᴴ S,
      Matrix.mul_assoc Sᴴ _ Qᴴ,restore hq]
  refine ⟨rowEffect (Qᴴ*S),f,rowEffect_psd _,?_,?_,?_⟩
  · rw [rowEffect_sum,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc Q,hq,one_mul]
  · rw [row_moment,← he,ht]
  · have he' : Qᴴ * (L*L) * Q = diagonal (fun i => ((f i ^ 2 : ℝ) : ℂ)) := by
      rw [← conj_product hq,he,diagonal_mul_diagonal]
      simp only [Complex.ofReal_mul,sq]
    rw [row_moment,← he',ht]

/-- Every feasible block gives a finite spectral experiment, and its second
moment is least among all feasible completions with the same F and K. -/
theorem least_report (h : (fromBlocks F K K Y).PosSemidef) :
    ∃ (L : Mat n) (H : n → Mat n) (f : n → ℝ), L.IsHermitian ∧
      (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = F ∧
      (∑ i, f i • H i) = K ∧ K = CFC.sqrt F * L * CFC.sqrt F ∧
      (∑ i, (f i)^2 • H i) = CFC.sqrt F * (L*L) * CFC.sqrt F ∧
      IsLeast {Y' : Mat n | (fromBlocks F K K Y').PosSemidef}
        (CFC.sqrt F * (L*L) * CFC.sqrt F) := by
  obtain ⟨L,hl,hk,hm⟩ := support_observable h
  obtain ⟨H,f,hH,hs,he,hy⟩ := observable_report (CFC.sqrt F) hl
  have hr := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)).isHermitian.eq
  rw [hr,CFC.sqrt_mul_sqrt_self _ (psd_corner_left h).nonneg] at hs
  rw [hr,← hk] at he
  rw [hr] at hy
  refine ⟨L,H,f,hl,hH,hs,he,hk,hy,?_,fun _ h' => hm _ h'⟩
  have hp := reported_sum hH f
  rw [hs,he,hy] at hp
  exact hp

#print axioms second_minimal
#print axioms support_observable
#print axioms observable_report
#print axioms least_report

/-- Squaring a real report after its first moment loses a positive operator.
The measurement can sum to a projection, or to any effect dominated by 1. -/
theorem reported_square {Ω : Type} [Fintype Ω] {H : Ω → Mat n}
    (hH : ∀ i, (H i).PosSemidef) (hs : (∑ i, H i) ≤ 1) (f : Ω → ℝ) :
    (∑ i, f i • H i)^2 ≤ ∑ i, (f i)^2 • H i := by
  have hz := block_diag_psd (Matrix.le_iff.mp hs) (PosSemidef.zero : (0 : Mat n).PosSemidef)
  have hp := (reported_sum hH f).add hz
  simp only [fromBlocks_add, add_sub_cancel, add_zero] at hp
  have he := second_minimal hp (A := ∑ i, f i • H i) (Matrix.mul_one _)
  rwa [Matrix.mul_one, (moment_swap hp).1.eq, ← sq] at he

omit [DecidableEq n] in
/-- The difference between information and a reported objective is a weighted
sum of squared score errors, including records of nominal probability zero. -/
theorem score_gap {Ω k : Type} [Fintype Ω] [Fintype k] {H : Ω → Mat n}
    {X D : Mat n} {U W : Matrix n k ℂ}
    (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hH : ∀ i, (H i).PosSemidef) (f : Ω → ℝ) :
    oneFisher H X D - firstObjective X D (∑ i, f i • H i) (∑ i, (f i)^2 • H i) =
      ∑ i, rp (H i) X * (f i - rp (H i) D / rp (H i) X)^2 := by
  rw [oneFisher, firstObjective, rp_sum, rp_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rp_smul, rp_smul, rp_comm D, rp_comm X]
  by_cases hz : rp (H i) X = 0
  · rw [null_outcome hX hD (hH i) hz,hz]
    simp
  · field_simp
    ring

/-- One measurement at this very total effect attains at least the proposed
program objective. The observable is chosen before X and D. -/
theorem block_to_measurement (h : (fromBlocks F K K Y).PosSemidef) :
    ∃ (H : n → Mat n) (f : n → ℝ), (∀ i, (H i).PosSemidef) ∧
      (∑ i, H i) = F ∧ (∑ i, f i • H i) = K ∧
      ∀ (k : Type) [Fintype k] (X D : Mat n) (U W : Matrix n k ℂ),
        X = U * Uᴴ → D = W * Uᴴ + U * Wᴴ →
          firstObjective X D K Y ≤ firstObjective X D K (∑ i, (f i)^2 • H i) ∧
          firstObjective X D K (∑ i, (f i)^2 • H i) ≤ oneFisher H X D := by
  obtain ⟨L,H,f,_,hp,hs,hk,_,hy,hm⟩ := least_report h
  refine ⟨H,f,hp,hs,hk,?_⟩
  intro k _ X D U W hX hD
  have hx : X.PosSemidef := hX.symm ▸ posSemidef_self_mul_conjTranspose U
  constructor
  · have ht := rp_nonneg hx (Matrix.le_iff.mp (hm.2 (show Y ∈ _ from h)))
    rw [rp_sub] at ht
    rw [hy,firstObjective,firstObjective]
    linarith only [ht]
  · rw [← hk, ← sub_nonneg,score_gap hX hD hp f]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (rp_nonneg (hp i) hx) (sq_nonneg _)

#print axioms reported_square
#print axioms score_gap
#print axioms block_to_measurement

end QuantumLearning.PaperAuditQ
