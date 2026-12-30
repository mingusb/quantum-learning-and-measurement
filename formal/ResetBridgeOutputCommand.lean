import ResetBridgeOutputQuery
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

def PerformsMap (budget m : ℕ) (F : Mat n → Mat a → Mat b) :=
  ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω m),
    Runs n b budget R ∧ ∀ V X, channelMap (R (fun _ => V)) X = F V X

omit [DecidableEq b] in
theorem finish (budget : ℕ) {L : Action n a b ι} (hl : Stage L) :
    PerformsMap budget 1 (fun V => channelMap (fun i => L i V)) :=
  ⟨ι,inferInstance,last L,.finish hl,fun _ _ => rfl⟩

omit [DecidableEq b] in
theorem PerformsMap.before {F : Mat n → Mat d → Mat b} (hf : PerformsMap budget m F)
    (hd : Fintype.card d ≤ budget) {L : Action n a d ι} (hl : Stage L) :
    PerformsMap budget (m+1) (fun V X => F V (channelMap (fun i => L i V) X)) := by
  obtain ⟨ω,_,R,hr,he⟩ := hf
  let R' : ∀ _ : ι, Paths n d b ω m := fun _ => R
  refine ⟨Σ _ : ι, ω,inferInstance,prepend L R',.step hd hl (fun _ => hr),?_⟩
  intro V X
  dsimp only
  rw [← he,channelMap,Fintype.sum_sigma]
  simpa only [R',prepend,Radius.compose,channelMap,Fintype.sum_prod_type] using
    Radius.map_compose (R (fun _ => V)) (fun i => L i V) X

omit [DecidableEq h] [DecidableEq e] in
theorem PerformsMap.sequential {F : Mat n → Mat a → Mat b} (hf : PerformsMap budget m F)
    (hk : Performs K f N D) (he : ∀ V X, returned K V X = F V X) :
    Sequential budget m f (Operations.cross N N) D := by
  obtain ⟨ω,_,R,hr,hr'⟩ := hf
  have ht : repeatOutput R = Radius.output K := by
    funext V
    rw [repeatOutput,← picture_apply,← picture_returned]
    exact congrArg picture (LinearMap.ext fun X => (hr' V X).trans (he V X).symm)
  refine ⟨ω,inferInstance,R,hr,?_⟩
  rw [ht,test_local]
  exact ⟨hk.nominal,hk.changes⟩

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.finish
#print axioms QuantumLearning.Reset.Output.PerformsMap.before
#print axioms QuantumLearning.Reset.Output.PerformsMap.sequential
