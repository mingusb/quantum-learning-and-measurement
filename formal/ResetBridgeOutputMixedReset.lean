import ResetBridgeOutputMixed
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Phase _root_.Phase.UnitaryMemory _root_.Phase.Operations
  _root_.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open _root_.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open _root_.Phase.Metrology

def mixedDecoder (G : Matrix b a ℂ) (τ : Mat b) : Option (b × a) → Matrix b a ℂ
  | none => G
  | some i => returner (CFC.sqrt τ) (CFC.sqrt (1 - Gᴴ * G)) i

theorem sqrt_gram {X : Mat a} (hx : X.PosSemidef) :
    (CFC.sqrt X)ᴴ * CFC.sqrt X = X ∧ CFC.sqrt X * (CFC.sqrt X)ᴴ = X := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ hx.nonneg]
  exact ⟨rfl,rfl⟩

theorem mixedDecoder_gram {G : Matrix b a ℂ} {τ : Mat b} (hg : (1 - Gᴴ * G).PosSemidef)
    (ht : τ.PosSemidef ∧ τ.trace = 1) : ∑ i, (mixedDecoder G τ i)ᴴ * mixedDecoder G τ i = 1 := by
  simp only [Fintype.sum_option,mixedDecoder,mixed_gram,(sqrt_gram ht.1).2,
    ht.2,one_smul,(sqrt_gram hg).1]
  abel

theorem mixedDecoder_map {G : Matrix b a ℂ} {τ : Mat b} (hg : (1 - Gᴴ * G).PosSemidef)
    (ht : τ.PosSemidef ∧ τ.trace = 1) (X : Mat a) :
    channelMap (mixedDecoder G τ) X = G * X * Gᴴ + ((1 - Gᴴ * G) * X).trace • τ := by
  rw [channelMap,Fintype.sum_option]
  change G * X * Gᴴ + channelMap (returner (CFC.sqrt τ) (CFC.sqrt (1 - Gᴴ * G))) X = _
  rw [mixed_map,(sqrt_gram ht.1).2,(sqrt_gram hg).1]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.sqrt_gram
#print axioms QuantumLearning.Reset.Output.mixedDecoder_gram
#print axioms QuantumLearning.Reset.Output.mixedDecoder_map
