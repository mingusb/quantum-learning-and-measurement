import ResetBridgeOutputLink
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

abbrev Schedule (n a b : Type) (m : ℕ) := (Fin m → Mat n) → Mat (b × a)

def result (R : Paths n a b ω m) : Schedule n a b m := fun Q => output (R Q)

def follow (P : W → Action n a d ι) (F : W → Schedule n d b m)
    (Q : Fin (m+1) → Mat n) (y : W) :=
  link (P y) (Q 0) (F y (Fin.tail Q))

def hang {η : W → Type} (P : W → Action n a d ι)
    (R : ∀ y, Paths n d b (η y) m) (x : κ → W) (w : κ → ℝ) :
    Paths n a b (Σ i : κ × ι, η (x i.1)) (m+1) :=
  prepend (sample P x w) (fun i : κ × ι => R (x i.1))

omit [Fintype n] [DecidableEq n] [DecidableEq b] [Fintype b] [MeasurableSpace W] in
theorem result_sample {η : W → Type} [∀ y, Fintype (η y)]
    (P : W → Action n a d ι) (R : ∀ y, Paths n d b (η y) m)
    (x : κ → W) {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (Q : Fin (m+1) → Mat n) :
    result (hang P R x w) Q = ∑ i, w i • follow P (fun y => result (R y)) Q (x i) := by
  simp only [result,output,Fintype.sum_sigma,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [follow,result,link_paths,← output_scale (hw i),output,Fintype.sum_prod_type]
  simp only [hang,prepend,sample,scale,LinearMap.smul_apply,Matrix.mul_smul]
  rfl

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.result_sample
