import EchoChannelAverage

/-!
# A single encoder and contraction for every external input

Factor the averaged Gram on the sensor input and external input. This
factor supplies the encoder directly, with the auxiliary index n × a.
The contraction comes from the positive Gram difference. No inverse of
a singular block and no choice depending on an external input is needed.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n a h : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype h] {m : ℕ} {K : Matrix h (Slots m n × a) ℂ} {U V : Mat n}
  {L : Matrix (n × (n × a)) a ℂ} {C : Matrix h (n × (n × a)) ℂ}

/-- The private register has exactly the product dimension of the
sensor and the external input. -/
def channelEncoder (B : Mat (n × a)) : Matrix (n × n × a) a ℂ :=
  Matrix.of fun v j => B v.2 (v.1,j)

/-- The only oracle call acts on the first factor. -/
def channelProbe (L : Matrix (n × n × a) a ℂ) (X : Mat n) :=
  (X ⊗ₖ (1 : Mat (n × a))) * L

lemma channelEncoder_action (B : Mat (n × a)) (X : Mat n) :
    carry n B * channelEmbed X = channelProbe (channelEncoder B) X := by
  ext ⟨i,j,k⟩ v
  simp [channelEmbed, channelProbe, channelEncoder, carry, Matrix.mul_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_comm]

lemma channelProbe_gram (L : Matrix (n × n × a) a ℂ) (hu : Uᴴ * U = 1) :
    (channelProbe L U)ᴴ * channelProbe L U = Lᴴ * L := by
  have he : (U ⊗ₖ (1 : Mat (n × a)))ᴴ * (U ⊗ₖ (1 : Mat (n × a))) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hu, Matrix.one_mul,
      one_kronecker_one]
  rw [channelProbe, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Lᴴ, he,
    Matrix.mul_one]

structure ChannelEcho (K : Matrix h (Slots m n × a) ℂ) (U : Mat n)
    (L : Matrix (n × n × a) a ℂ) (C : Matrix h (n × n × a) ℂ) : Prop where
  encoder : Lᴴ * L = 1
  defect : (1 - Cᴴ * C).PosSemidef
  contract : ∀ x, ‖act C x‖ ≤ ‖x‖
  identity : ∀ X, C * channelProbe L X = channelMean K U * channelEmbed X
  nominal : C * channelProbe L U = channelOutput K U
  output : ∀ V, Vᴴ * V = 1 → (channelOutput K V)ᴴ * channelOutput K V = 1

theorem ChannelEcho.probe_isometry (he : ChannelEcho K U L C) (hv : Vᴴ * V = 1) :
    (channelProbe L V)ᴴ * channelProbe L V = 1 :=
  (channelProbe_gram L hv).trans he.encoder

theorem channel_echo_exists (hm : 0 < m) (ht : ChannelTest K) (hu : Uᴴ * U = 1) :
    ∃ (L : Matrix (n × n × a) a ℂ) (C : Matrix h (n × n × a) ℂ), ChannelEcho K U L C := by
  obtain ⟨R,hR,hg⟩ := ht.gram hm hu
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.nonneg
  rw [star_eq_conjTranspose] at hb
  rw [hb, ← carry_mul, ← carry_adjoint] at hg
  have hp := channelGram_bound hm K U
  rw [hg] at hp
  obtain ⟨C,hc,hop⟩ := echo_factor _ _ hp
  have hi (X : Mat n) : C * channelProbe (channelEncoder B) X =
      channelMean K U * channelEmbed X := by
    rw [← channelEncoder_action, ← Matrix.mul_assoc, hop]
  refine ⟨channelEncoder B,C,?_,hc,echo_contract hc,hi,
    (hi U).trans (channelMean_nominal hm K U),fun _ hv => ht.output hv⟩
  have hs := ht.gram_nominal hm hu
  rw [hg, ← Matrix.mul_assoc, Matrix.mul_assoc, ← conjTranspose_mul,
    channelEncoder_action, channelProbe_gram _ hu] at hs
  exact hs

#print axioms channelEncoder_action
#print axioms ChannelEcho.probe_isometry
#print axioms channel_echo_exists

end Phase.UnitaryMemory
