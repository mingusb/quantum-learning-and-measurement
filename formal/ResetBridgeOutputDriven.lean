import ResetBridgeOutputCircuit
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

omit [DecidableEq b] in
theorem Circuit.prior {G : Mat n → Mat (n × d) → Mat b}
    (hg : Circuit m G) :
    Circuit (m+1) (fun V X => G V ((V ⊗ₖ (1:Mat d)) * X * (V ⊗ₖ (1:Mat d))ᴴ)) := by
  obtain ⟨z,ω,_,R,hr,he⟩ := hg
  let L := (1:Mat (n × d))
  have hl : Stage (query L (fun _ : Unit => L)) :=
    query_stage (by simp [L]) (by simp [L])
  let u := max z (Fintype.card (n × d))
  have hh := hr.lift (v := fun _ => u) (fun _ => le_max_left _ _)
  refine ⟨u,_,_,_,.step (η := fun _ => ω) (R := fun _ => R)
    (le_max_right _ _) hl (fun _ => hh),fun V X => ?_⟩
  dsimp only
  rw [← he]
  simp only [channelMap,Fintype.sum_sigma,Fintype.sum_unique,prepend,query,L,
    LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_one,Matrix.one_mul,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq b] in
theorem driven_before (hF : Driven n a m F) {G : Mat n → Mat d → Mat b}
    (hg : Circuit k G) : Circuit (m+k) (fun V X => G V (F V * X * (F V)ᴴ)) := by
  induction hF generalizing k with
  | start hl => simpa only [Nat.zero_add] using hg.first _ hl
  | change _ hq ih =>
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using ih (hg.first _ hq)
  | query _ ih =>
    simpa only [Nat.succ_add, Nat.add_succ,conjTranspose_mul,Matrix.mul_assoc] using ih hg.prior

omit [DecidableEq b] in
theorem driven_release (hF : Driven n a m F) (hm : 0 < m)
    {P : ι → Matrix b d ℂ} (hp : ∑ i, (P i)ᴴ * P i = 1) :
    Circuit m (fun V X => channelMap P (F V * X * (F V)ᴴ)) := by
  induction hF with
  | start _ => exact (lt_irrefl _ hm).elim
  | change _ hq ih =>
    simpa only [channelMap,conjTranspose_mul,Matrix.mul_assoc] using
      ih hm (channel_compose_complete hp hq)
  | query hd _ =>
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using driven_before hd (Circuit.finish hp)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Circuit.prior
#print axioms QuantumLearning.Reset.Output.driven_before
#print axioms QuantumLearning.Reset.Output.driven_release
