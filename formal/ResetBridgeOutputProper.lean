import ResetBridgeOutputScale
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

def Proper (G : Mat (Entry n a)) : Prop :=
  ∀ {κ : Type} [Fintype κ] (Z : κ → Mat n), ∑ i, (Z i)ᴴ * Z i = 1 →
    ∑ i, read (Z i) G = 1

theorem normal_iff [Nonempty n] (G : Mat (Entry n a)) : Normal G ↔ Proper G := by
  constructor
  · intro h κ _ Z hz
    simpa only [one_smul] using h Z 1 (by rwa [one_smul])
  intro h κ _ Z c hz
  by_cases hc : c = 0
  · subst c
    rw [zero_smul] at hz ⊢
    have hu : read 1 G = 1 := by simpa using h (fun _ : Unit => 1) (by simp)
    have ht := h (fun i : Option κ => i.elim 1 Z) (by simp [Fintype.sum_option,hz])
    simpa [Fintype.sum_option,hu] using ht
  obtain ⟨r,hr⟩ := mass_rescale (mass_nonneg hz) hc
  have ht := h (fun i => r • Z i) (by
    simp only [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      ← Finset.smul_sum,hz]
    rw [mul_comm r,hr,one_smul])
  simp only [read_smul,← Finset.smul_sum] at ht
  calc
    _ = c • ((star r * r) • ∑ i, read (Z i) G) := by
      rw [smul_smul,mul_comm c,hr,one_smul]
    _ = _ := by rw [ht]

omit [DecidableEq b] in
theorem proper_stage [Nonempty n] (L : Action n a b ι) :
    Stage L ↔ ∀ {κ : Type} [Fintype κ] (Z : κ → Mat n), ∑ i, (Z i)ᴴ * Z i = 1 →
      ∑ i, ∑ j, (L j (Z i))ᴴ * L j (Z i) = 1 := by
  rw [stage_iff,normal_iff]
  simp only [Proper,read_key]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.normal_iff
#print axioms QuantumLearning.Reset.Output.proper_stage
