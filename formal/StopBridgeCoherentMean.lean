import StopBridgeUniformLabel

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}
open Phase.Operations

variable {K : Matrix B (Slots m D × A) ℂ} {U : Mat D}
  {L : Matrix (D × R) A ℂ} {J : Matrix (B × Fin m) (D × R) ℂ}

def prepared (L : Matrix (D × R) A ℂ) (X : Mat D) := (X ⊗ₖ (1 : Mat R)) * L

structure Dilation (K : Matrix B (Slots m D × A) ℂ) (U : Mat D)
    (L : Matrix (D × R) A ℂ) (J : Matrix (B × Fin m) (D × R) ℂ) : Prop where
  minimal : Minimal L
  readout : Jᴴ * J = 1
  identity : ∀ X : Mat D,
    J * prepared L X = superpose (fun i => channelBranch K U i * channelEmbed X)

theorem Dilation.nominal (h : Dilation K U L J) :
    J * prepared L U = label B m * channelOutput K U := by
  rw [h.identity,label_mul]
  simp only [channelBranch_nominal]

theorem Dilation.encoder (h : Dilation K U L J) (hm : 0 < m) (ht : ChannelTest K)
    (hu : Uᴴ * U = 1) : Lᴴ * L = 1 := by
  have hb := congrArg (fun M : Matrix (B × Fin m) A ℂ => Mᴴ*M) h.nominal
  have hg {H : Type} [Fintype H] {I : Type} [Fintype I] [DecidableEq I]
      (X : Matrix H I ℂ) (Y : Matrix I A ℂ) (hx : Xᴴ * X = 1) :
      (X * Y)ᴴ * (X * Y) = Yᴴ * Y := by
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Yᴴ,hx,Matrix.mul_one]
  have hv : ((U ⊗ₖ (1 : Mat R))ᴴ * (U ⊗ₖ (1 : Mat R))) = 1 := by
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,hu,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [hg _ _ h.readout,hg _ _ (label_isometry hm),ht.output hu,prepared,hg _ _ hv] at hb
  exact hb

def selection (J : Matrix (B × Fin m) (D × R) ℂ) := (label B m)ᴴ * J

theorem Dilation.projects (h : Dilation K U L J) (X : Mat D) :
    selection J * prepared L X = channelMean K U * channelEmbed X := by
  rw [selection,Matrix.mul_assoc,h.identity,average_projection,channelMean,matrixMean,
    matrixMean,Matrix.smul_mul,Matrix.sum_mul]

theorem Dilation.defect (h : Dilation K U L J) (hm : 0 < m) :
    (1 - (selection J)ᴴ * selection J).PosSemidef ∧
      (1 - (selection J)ᴴ * selection J) * prepared L U = 0 := by
  refine ⟨compress_isometries (label_isometry hm) h.readout,?_⟩
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h.projects,channelMean_nominal hm,
    selection,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc,← h.nominal,← Matrix.mul_assoc,h.readout,Matrix.one_mul,sub_self]

theorem average_dilation (hm : 0 < m) (ht : ChannelTest K) (hu : Uᴴ * U = 1) :
    ∃ (r : ℕ) (L : Matrix (D × Fin r) A ℂ) (J : Matrix (B × Fin m) (D × Fin r) ℂ),
      r ≤ Fintype.card D * Fintype.card A ∧ Lᴴ * L = 1 ∧ Dilation K U L J := by
  obtain ⟨G,hg,he⟩ := ht.gram hm hu
  let H := superpose (channelBranch K U)
  have hh : Hᴴ * H = carry D G := (superpose_gram _).trans he
  obtain ⟨L,J,hL,hJ,hi⟩ := thin_probe hg hh
  have ha : Dilation K U L J := by
    refine ⟨hL,hJ,fun X => ?_⟩
    exact (hi X).trans (superpose_mul _ _)
  exact ⟨G.rank,L,J,(Matrix.rank_le_card_width _).trans_eq (Fintype.card_prod _ _),
    ha.encoder hm ht hu,ha⟩

omit [DecidableEq B] in
theorem Dilation.literal (h : Dilation K U L J) (X : Mat D) :
    J * prepared L X =
      superpose (fun i => probes K (Function.update (fun _ => U) i X)) := by
  rw [h.identity]
  simp only [probes_insertion]

#print axioms average_dilation
#print axioms Dilation.defect
#print axioms Dilation.literal
end Phase.Radius
