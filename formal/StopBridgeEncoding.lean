import StopBridgeProbeRank
import StopBridgeReplica
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

def roundTrip (I : Matrix (n × r) d ℂ) (U X : Mat n) : Mat d :=
  Iᴴ * (((X*Uᴴ) ⊗ₖ (1:Mat r))*I)

structure Encoding (A : Axis p → Mat n) (Y : Images p a h) (d : Type) [Fintype d]
    [DecidableEq d] (q : Type) [Fintype q] [DecidableEq q] where
  state : Matrix d a ℂ
  embed : Matrix (n × q) d ℂ
  readout : Matrix h d ℂ
  launch : stateᴴ * state = 1
  isometry : embedᴴ * embed = 1
  defect : (1-readoutᴴ*readout).PosSemidef
  nominal : readout * state = Y none
  inserts : ∀ i, readout * roundTrip embed (A none) (A i) * state = Y i

omit [DecidableEq h] [Fintype d] in
theorem readout_contract {C : Matrix h k ℂ} {I : Matrix k d ℂ}
    (hc : (1-Cᴴ*C).PosSemidef) (hi : Iᴴ*I = 1) :
    (1-(C*I)ᴴ*(C*I)).PosSemidef := by
  have hh := test_contraction (X:=I) hc
  rwa [hi] at hh

theorem restore_input (A : Axis p → Mat n) (hu : (A none)ᴴ * A none = 1)
    (L : Matrix (n × n × a) a ℂ) (i : Axis p) :
    ((A i * (A none)ᴴ) ⊗ₖ (1 : Mat (n × a))) * samples L A none = samples L A i := by
  simp only [samples,channelProbe]
  rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_assoc,hu,Matrix.mul_one,
    Matrix.one_mul]

omit [DecidableEq h] in
theorem encode_from_contraction {Y : Images p a h}
    (hu : (A none)ᴴ * A none = 1) (hy : (Y none)ᴴ * Y none = 1)
    {L : Matrix (n × n × a) a ℂ} {C : Matrix h (n × n × a) ℂ}
    (hl : Lᴴ * L = 1) (hc : (1 - Cᴴ*C).PosSemidef)
    (he : ∀ i, C * samples L A i = Y i) (hr : C.rank = (bundle Y).rank) :
    Nonempty (Encoding A Y (Fin (bundle Y).rank) (n × a)) := by
  obtain ⟨I,hi,hm⟩ := span_embedding Cᴴ ((Matrix.rank_conjTranspose _).trans hr)
  have hv := congrArg Matrix.conjTranspose hm
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_conjTranspose,← Matrix.mul_assoc] at hv
  have hu' : (samples L A none)ᴴ * samples L A none = 1 :=
    (channelProbe_gram L hu).trans hl
  have hz : (C * samples L A none)ᴴ * (C * samples L A none) =
      (samples L A none)ᴴ * samples L A none := by rw [he,hy,hu']
  have ht := retain hc hz hv
  refine ⟨⟨Iᴴ * samples L A none,I,C*I,?_,hi,readout_contract hc hi,?_,?_⟩⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,ht,hu']
  · rw [Matrix.mul_assoc,ht,he]
  intro i
  rw [roundTrip,← Matrix.mul_assoc (C*I) Iᴴ,hv,Matrix.mul_assoc,Matrix.mul_assoc,ht,restore_input _ hu,he]

theorem Program.encoding (hp : Program m A N D Φ Y) (hu : (A none)ᴴ * A none = 1)
    (hn : Nᴴ*N = 1) : Nonempty (Encoding A Y (Fin (bundle Y).rank) (n × a)) ∧
    (bundle Y).rank ≤ Fintype.card a * finrank ℂ (directions A) ∧
    Fintype.card a * finrank ℂ (directions A) ≤
      Fintype.card a * min (p+1) (Fintype.card n^2) := by
  obtain ⟨L,hl,rfl⟩ := hp.ucp.dilate
  obtain ⟨C,hc,he,hr⟩ := ranked_factor _ _ ((gram_test _ _ _).mp hp.gram)
  rw [bundle_mul] at he
  have hh := congrFun (bundle_injective he)
  exact ⟨encode_from_contraction hu (by rw [hp.nominal,hn]) hl hc hh hr,
    bundle_rank_bound hh⟩

#print axioms encode_from_contraction
#print axioms Program.encoding
end Phase.Operations
