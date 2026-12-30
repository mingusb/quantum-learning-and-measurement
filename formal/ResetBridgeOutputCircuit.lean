import ResetBridgeOutputSharedCircuit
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
variable {F : Mat n → Matrix d a ℂ} {R : Paths n a b ω m}

def Circuit (m : ℕ) (F : Mat n → Mat a → Mat b) :=
  ∃ (z : ℕ) (ω : Type) (_ : Fintype ω) (R : Paths n a b ω m),
    Layout n b (fun _ => z) R ∧ ∀ V X, channelMap (R (fun _ => V)) X = F V X

omit [DecidableEq b] in
theorem Layout.lift {u v : ℕ → ℕ} (hr : Layout n b u R) (hu : ∀ j, u j ≤ v j) :
    Layout n b v R := by
  induction hr generalizing v with
  | finish h => exact .finish h
  | step hd h _ ih =>
    exact .step (hd.trans (hu 0)) h (fun i => ih i (fun j => hu (j+1)))

omit [DecidableEq b] in
theorem Circuit.first {G : Mat n → Mat d → Mat b}
    (hg : Circuit m G) (L : Matrix d a ℂ) (hl : Lᴴ * L = 1) :
    Circuit m (fun V X => G V (L * X * Lᴴ)) := by
  obtain ⟨z,ω,_,R,hr,he⟩ := hg
  obtain ⟨ι,_,B,hb,hf⟩ := hr.prepared (T := fun _ : Unit => L) (by simp [hl])
  refine ⟨z,ι,inferInstance,B,hb,fun V X => ?_⟩
  have hx := hf (fun _ => V) X
  rw [decode_paths,decode_paths,he] at hx
  simpa only [channelMap,Fintype.sum_unique] using hx

omit [DecidableEq b] in
theorem Circuit.finish {P : ι → Matrix b (n × d) ℂ} (hp : ∑ i, (P i)ᴴ * P i = 1) :
    Circuit 1 (fun V X => channelMap P ((V ⊗ₖ (1:Mat d)) * X * (V ⊗ₖ (1:Mat d))ᴴ)) := by
  let L := (1:Mat (n × d))
  refine ⟨0,_,_,_,.finish (query_stage (L := L) (by simp [L]) hp),fun V X => ?_⟩
  change channelMap (fun i => query L P i V) X = _
  simpa only [L,Matrix.one_mul,conjTranspose_one,Matrix.mul_one] using query_map L P V X

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Layout.lift
#print axioms QuantumLearning.Reset.Output.Circuit.first
#print axioms QuantumLearning.Reset.Output.Circuit.finish
