import ResetBridgeOutputCommand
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

def launch (L : Action n d b ι) (U : Matrix d a ℂ) : Action n a b ι :=
  fun i => {
    toFun V := L i V * U
    map_add' X Y := by rw [map_add,Matrix.add_mul]
    map_smul' c X := by rw [map_smul,Matrix.smul_mul]; rfl }

def collect (L : Action n a d ι) (P : κ → Matrix b d ℂ) : Action n a b (ι × κ) :=
  fun i => {
    toFun V := P i.2 * L i.1 V
    map_add' X Y := by rw [map_add,Matrix.mul_add]
    map_smul' c X := by rw [map_smul,Matrix.mul_smul]; rfl }

omit [DecidableEq b] in
theorem launch_stage {L : Action n d b ι} (hl : Stage L)
    {U : Matrix d a ℂ} (hu : Uᴴ * U = 1) :
    Stage (launch L U) := by
  intro ζ _ Z c hz
  have he := sum_through U (fun i : ζ × ι => L i.2 (Z i.1))
    (c := c) (by rw [Fintype.sum_prod_type]; exact hl _ _ hz)
  rwa [Fintype.sum_prod_type,hu] at he

omit [DecidableEq b] in
theorem collect_stage {L : Action n a d ι} (hl : Stage L)
    {P : κ → Matrix b d ℂ} (hp : ∑ j, (P j)ᴴ * P j = 1) :
    Stage (collect L P) := by
  intro ζ _ Z c hz
  refine Eq.trans ?_ (hl Z c hz)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (sum_through (L j (Z i)) P (c := 1) (by rw [one_smul,hp])).trans (one_smul _ _)

omit [Fintype n] [DecidableEq n] [DecidableEq a] [Fintype b] [DecidableEq b]
  [DecidableEq d] in
theorem launch_map (L : Action n d b ι) (U : Matrix d a ℂ) (V : Mat n) (X : Mat a) :
    channelMap (fun i => launch L U i V) X =
      channelMap (fun i => L i V) (U * X * Uᴴ) := by
  simp only [channelMap,launch,LinearMap.coe_mk,AddHom.coe_mk,conjTranspose_mul,
    Matrix.mul_assoc]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.launch_stage
#print axioms QuantumLearning.Reset.Output.collect_stage
#print axioms QuantumLearning.Reset.Output.launch_map
