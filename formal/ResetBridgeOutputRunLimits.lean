import ResetBridgeOutputRunBounds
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

open Asymptotics
variable {α : Type} {l : Filter α} {δ : α → ℝ}
variable {M N : α → ℕ}

theorem state_run_limit (h : ∀ᶠ x in l, 2 ≤ M x ∧ 0 < N x ∧ 0 ≤ δ x) :
    Tendsto (fun x => stateRun (M x) (N x) (δ x)) l (𝓝 0) ↔
      δ =o[l] (fun x => (N x : ℝ) ^ (-(1/4 : ℝ)) / M x) := by
  apply precise_rate
  · filter_upwards [h] with x hx
    have hm : 0 < M x := Nat.lt_of_succ_lt hx.1
    have hn := hx.2.1
    positivity
  · filter_upwards [h] with x hx
    rw [square_ratio, show (1/4:ℝ)*2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    exact state_run hx.1 hx.2.1 hx.2.2

theorem channel_run_limit (h : ∀ᶠ x in l, 2 ≤ M x ∧ 0 < N x ∧ 0 ≤ δ x) :
    Tendsto (fun x => channelRun (M x) (N x) (δ x)) l (𝓝 0) ↔
      δ =o[l] (fun x => (N x : ℝ) ^ (-(1/2 : ℝ)) / M x) := by
  apply precise_rate
  · filter_upwards [h] with x hx
    have hm : 0 < M x := Nat.lt_of_succ_lt hx.1
    have hn := hx.2.1
    positivity
  · filter_upwards [h] with x hx
    rw [square_ratio, show (1/2:ℝ)*2 = 1 by norm_num,Real.rpow_one]
    exact channel_run hx.1 hx.2.1 hx.2.2

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.state_run_limit
#print axioms QuantumLearning.Reset.Output.channel_run_limit
