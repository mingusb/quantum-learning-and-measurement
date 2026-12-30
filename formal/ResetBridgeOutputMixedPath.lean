import ResetBridgeOutputResidual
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
variable {W : Matrix b (Slots m n × a) ℂ}
  {L : Matrix (n × r) a ℂ} {J : Matrix (b × Fin m) (n × r) ℂ}
variable {τ : Mat b}

def mixedPath (U : Mat n) (L : Matrix (n × r) a ℂ)
    (J : Matrix (b × Fin m) (n × r) ℂ) (τ : Mat b) (V : Mat n)
    (i : Option (b × n × r)) : Matrix b a ℂ :=
  mixedDecoder (selection J) τ i * prepared L (pureGate m U V)

theorem mixedPath_complete (hd : Dilation W U L J) (hm : 0 < m) (ht : ChannelTest W)
    (hu : Uᴴ * U = 1) (hτ : τ.PosSemidef ∧ τ.trace = 1) (hv : Vᴴ * V = 1) :
    ∑ i, (mixedPath U L J τ V i)ᴴ * mixedPath U L J τ V i = 1 :=
  channel_compose_complete (mixedDecoder_gram (hd.defect hm).1 hτ)
    (prepared_unit (hd.encoder hm ht hu) (pureGate_unitary hu hv))

theorem mixedPath_error (hd : Dilation W U L J) (hm : 0 < m) (ht : ChannelTest W)
    (hu : Uᴴ * U = 1) (hτ : τ.PosSemidef ∧ τ.trace = 1) (hv : Vᴴ * V = 1)
    (X : Mat (a × d)) :
    channelTraceNorm (channelTarget (channelOutput W V) X -
      channelAmplify (mixedPath U L J τ V) X) / 2 ≤
        channelRadius m ‖V-U‖ * channelTraceNorm X := by
  have hr := mixedPath_complete hd hm ht hu hτ hv
  have hX : 0 ≤ channelTraceNorm X := traceNorm_nonneg _
  rw [channelRadius,min_mul_of_nonneg _ _ hX,one_mul]
  refine le_min (channelAmplify_cap hr (ht.output hv) X) ?_
  refine (channelAmplify_error hr (ht.output hv) X).trans ?_
  refine mul_le_mul_of_nonneg_right (add_le_add (selected_taylor hd hm ht hu hv) ?_) hX
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  change ‖1 - (selection J * prepared L (pureGate m U V))ᴴ *
    (selection J * prepared L (pureGate m U V))‖ ≤ _
  rw [channel_defect_gram (residual_sum (hd.defect hm).1)
    (prepared_unit (hd.encoder hm ht hu) (pureGate_unitary hu hv)),
    Matrix.l2_opNorm_conjTranspose_mul_self,← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (residual_bound hd hm ht hu hv) _

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.mixedPath_complete
#print axioms QuantumLearning.Reset.Output.mixedPath_error
