import ResetBridgeOutputUniform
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

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι]
  {ν : Measure ι} [IsProbabilityMeasure ν]
  {η : ι → Type} [∀ i, Fintype (η i)]

omit [Fintype n] [DecidableEq n] in
theorem uniform_link (L : Action n a d ι) (R : ∀ i, Paths n d b (η i) m)
    (hu : ∀ i, ν.real {i} = (Fintype.card ι : ℝ)⁻¹) (Q : Fin (m+1) → Mat n) :
    result (prepend L R) Q = ∫ i, follow
      (fun j => scale (Fintype.card ι : ℝ) (fun _ : Unit => L j))
      (fun j => result (R j)) Q i ∂ν := by
  rw [integral_fintype Integrable.of_finite,result,output,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : follow (fun j => scale (Fintype.card ι : ℝ) (fun _ : Unit => L j))
      (fun j => result (R j)) Q i =
      (Fintype.card ι : ℝ) • output
        (fun x => R i (Fin.tail Q) x * L i (Q 0)) := by
    rw [follow,result,link_paths,← output_scale (by positivity),output,Fintype.sum_prod_type,
      Fintype.sum_unique,output]
    simp only [scale,LinearMap.smul_apply,Matrix.mul_smul]
  rw [hu,he,inv_smul_smul₀ (by positivity : (Fintype.card ι : ℝ) ≠ 0)]
  rfl

theorem Layout.broad [ha : Nonempty a] (hr : Layout n b cap R) :
    Broad n b cap (result R) := by
  classical
  revert ha
  induction hr with
  | @finish cap a ω _ _ _ L hL =>
    intro ha
    obtain ⟨hw,_⟩ := stage_live hL
    let _ : MeasurableSpace ω := ⊤
    let _ : MeasurableSingletonClass ω := ⟨fun _ => trivial⟩
    obtain ⟨μ,_,hu⟩ := uniform ω
    exact .finish (uniform_stage hL hu) (fun _ => Integrable.of_finite)
      (fun Q => uniform_end L hu (Q 0))
  | @step cap a d ω _ _ _ _ _ η _ m L R hd hL hR ih =>
    intro ha
    obtain ⟨hw,hd'⟩ := stage_live hL
    let _ : MeasurableSpace ω := ⊤
    let _ : MeasurableSingletonClass ω := ⟨fun _ => trivial⟩
    obtain ⟨μ,_,hu⟩ := uniform ω
    exact .step hd (uniform_stage hL hu) (fun i => ih i) (fun _ => Integrable.of_finite)
      (fun Q => uniform_link L R hu Q)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.uniform_link
#print axioms QuantumLearning.Reset.Output.Layout.broad
