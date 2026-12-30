import ResetBridgeOutputAdaptive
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
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {L : Action n a b ι} {P : W → Action n a b ι}

omit [Fintype n] [DecidableEq n] [Fintype a] in
theorem embed_smul (V : Mat n) (c : ℂ) :
    channelEmbed (a := a) (c • V) = c • channelEmbed V := by
  ext u x
  simp [channelEmbed]

omit [DecidableEq n] in
theorem read_smul (V : Mat n) (c : ℂ) (G : Mat (Entry n a)) :
    read (c • V) G = (star c * c) • read V G := by
  rw [read,embed_smul,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,read]

theorem mass_nonneg [Nonempty n] {Z : κ → Mat n} {c : ℂ}
    (hz : ∑ i, (Z i)ᴴ * Z i = c • (1:Mat n)) : 0 ≤ c := by
  have hp : (c • (1:Mat n)).PosSemidef := hz ▸
    posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _
  obtain ⟨x⟩ := (inferInstance : Nonempty n)
  simpa using (hp.diag_nonneg : 0 ≤ (c • (1:Mat n)) x x)

theorem mass_rescale {c : ℂ} (hc : 0 ≤ c) (hn : c ≠ 0) :
    ∃ r : ℂ, (star r * r) * c = 1 := by
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp hc
  refine ⟨(Real.sqrt c.re : ℂ)⁻¹,?_⟩
  rw [star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,
    ← Complex.ofReal_mul,Real.mul_self_sqrt hr,
    show (c.re:ℂ) = c by apply Complex.ext <;> simp [hi],inv_mul_cancel₀ hn]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.embed_smul
#print axioms QuantumLearning.Reset.Output.read_smul
#print axioms QuantumLearning.Reset.Output.mass_nonneg
#print axioms QuantumLearning.Reset.Output.mass_rescale
