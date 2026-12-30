import ResetBridgeOutputCost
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
open Reuse.Records

theorem composite_trace (B : ι → Matrix d a ℂ) (T : ω → Matrix b d ℂ) {c : ℝ}
    (ht : (∑ j, (T j)ᴴ * T j) ≤ c • (1:Mat d)) :
    ‖output (fun x : ι × ω => T x.2 * B x.1)‖ ≤ c * (∑ i, (B i)ᴴ * B i).trace.re := by
  refine (Block.Learn.norm_le_trace (output_positive _).nonneg).trans ?_
  rw [output_trace,Fintype.sum_prod_type]
  have hu := trace_real (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    energy_through (B i) T ht)
  rw [← Finset.smul_sum,trace_smul,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hu
  exact hu

set_option maxHeartbeats 450000 in
theorem link_bound (L : Action n a d ι) (V : Mat n)
    {S : Schedule n d b m} (hs : Broad n b cap S) (Q : Fin m → Mat n) :
    ‖link L V (S Q)‖ ≤ power Q * (read V (key L)).trace.re := by
  obtain ⟨ω,_,R,hr,rfl⟩ := hs.finite
  rw [result,link_paths,read_key]
  exact composite_trace (fun i => L i V) (R Q) (path_energy (hr.runs (bounded _ _)) Q)

def cost (V : Mat n) : Mat (Entry n a) →ₗ[ℝ] ℝ where
  toFun G := (read V G).trace.re
  map_add' G H := by
    simp only [read,Matrix.mul_add,Matrix.add_mul,trace_add,Complex.add_re]
  map_smul' c G := by
    simp only [read,Matrix.mul_smul,Matrix.smul_mul,trace_smul,Complex.real_smul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      RingHom.id_apply,smul_eq_mul]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.composite_trace
#print axioms QuantumLearning.Reset.Output.link_bound
