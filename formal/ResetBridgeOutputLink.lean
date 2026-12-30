import ResetBridgeOutputSample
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

def terminal (L : Action n a b ι) (V : Mat n) := output (fun i => L i V)

def link (L : Action n a d ι) (V : Mat n) (T : Mat (b × d)) :=
  picture ((decode T).comp (Radius.Slot.applyK (fun i => L i V)))

omit [DecidableEq b] [Fintype b] [Fintype n] [DecidableEq n] in
theorem link_paths (L : Action n a d ι) (V : Mat n) (B : ω → Matrix b d ℂ) :
    link L V (output B) = output (fun i : ι × ω => B i.2 * L i.1 V) := by
  rw [link,← picture_apply,decode_picture,← picture_apply]
  exact congrArg picture (LinearMap.ext fun X =>
    (Radius.map_compose B (fun i => L i V) X).symm)

omit [DecidableEq b] [Fintype b] [DecidableEq a] [Fintype a] in
theorem output_scale {w : ℝ} (hw : 0 ≤ w) (B : ι → Matrix b a ℂ) :
    output (fun i => (Real.sqrt w : ℂ) • B i) = w • output B := by
  ext i j
  rw [output,output,Finset.smul_sum,Matrix.sum_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [outer_apply,Matrix.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal]
  rw [← Complex.coe_smul,smul_eq_mul]
  calc
    _ = ((Real.sqrt w:ℂ) * Real.sqrt w) *
        (B x i.1 i.2 * starRingEnd ℂ (B x j.1 j.2)) := by ring
    _ = _ := by rw [← Complex.ofReal_mul,Real.mul_self_sqrt hw]

omit [DecidableEq b] [Fintype b] [DecidableEq a] [Fintype a] [DecidableEq n] [Fintype n]
  [MeasurableSpace W] in
theorem terminal_sample (P : W → Action n a b ι) (x : κ → W) {w : κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (V : Mat n) :
    terminal (sample P x w) V = ∑ i, w i • terminal (P (x i)) V := by
  rw [terminal,output,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => output_scale (hw i) (fun j => P (x i) j V)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.link_paths
#print axioms QuantumLearning.Reset.Output.output_scale
#print axioms QuantumLearning.Reset.Output.terminal_sample
