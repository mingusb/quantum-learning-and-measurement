import ResetBridgeOutputEnergy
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

def power (Q : Fin m → Mat n) : ℝ := ∏ j, energy (Q j)

theorem power_nonneg (Q : Fin m → Mat n) : 0 ≤ power Q :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

omit [DecidableEq b] in
theorem path_energy (hr : Runs n b budget R) (Q : Fin m → Mat n) :
    (∑ i, (R Q i)ᴴ * R Q i) ≤ power Q • (1:Mat a) := by
  induction hr with
  | @finish a ω _ _ _ L hL =>
    rw [power,Fintype.prod_unique]
    exact stage_energy hL (Q 0)
  | @step a d ω _ _ _ _ _ η _ m L R hd hL hR ih =>
    let c := power (Fin.tail Q)
    have hc : 0 ≤ c := power_nonneg _
    rw [Fintype.sum_sigma,show power Q = c * energy (Q 0) by
      rw [power,Fin.prod_univ_succ,mul_comm]; rfl,← smul_smul]
    refine le_trans (b := ∑ x, c • ((L x (Q 0))ᴴ * L x (Q 0))) ?_ ?_
    · exact Finset.sum_le_sum fun x _ =>
        energy_through (L x (Q 0)) (R x (Fin.tail Q)) (ih x (Fin.tail Q))
    rw [← Finset.smul_sum]
    exact smul_le_smul_of_nonneg_left (stage_energy hL (Q 0)) hc

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.power_nonneg
#print axioms QuantumLearning.Reset.Output.path_energy
