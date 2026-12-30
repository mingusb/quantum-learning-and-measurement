import ResetBridgeOutputRender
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

def energy (V : Mat n) : ℝ := ‖Vᴴ * V‖

theorem augment (V : Mat n) :
    ∃ Z : Mat n, Vᴴ * V + Zᴴ * Z = energy V • (1:Mat n) := by
  let H := energy V • (1:Mat n) - Vᴴ * V
  have hh : 0 ≤ H := by
    apply sub_nonneg.mpr
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg _)
      (posSemidef_conjTranspose_mul_self V).nonneg).mp le_rfl
  refine ⟨CFC.sqrt H,?_⟩
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ hh]
  exact add_sub_cancel _ _

omit [DecidableEq b] in
theorem stage_energy (hl : Stage L) (V : Mat n) :
    (∑ i, (L i V)ᴴ * L i V) ≤ energy V • (1:Mat a) := by
  obtain ⟨Z,hz⟩ := augment V
  have he := hl (fun t : Bool => if t then V else Z) (energy V)
    (by simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,Complex.coe_smul,hz])
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,Complex.coe_smul] at he
  rw [← he]
  exact le_add_of_nonneg_right (posSemidef_sum _ fun _ _ =>
    posSemidef_conjTranspose_mul_self _).nonneg

omit [DecidableEq a] [Fintype a] [DecidableEq b] in
theorem energy_through (T : Matrix d a ℂ) (B : ι → Matrix b d ℂ) {c : ℝ}
    (he : ∑ i, (B i)ᴴ * B i ≤ c • (1:Mat d)) :
    (∑ i, (B i * T)ᴴ * (B i * T)) ≤ c • (Tᴴ * T) := by
  have hp := (Matrix.le_iff.mp he).conjTranspose_mul_mul_same T
  rw [Matrix.le_iff]
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc,conjTranspose_mul] using hp

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.augment
#print axioms QuantumLearning.Reset.Output.stage_energy
#print axioms QuantumLearning.Reset.Output.energy_through
