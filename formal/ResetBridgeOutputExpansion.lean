import ResetBridgeOutputProgram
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

def unitWire (s : n × n) : Mat n := Matrix.single s.1 s.2 1

def product (Q : Fin m → Mat n) (s : Slots m n) := ∏ i, choiKet (Q i) (s i)

def tuple (s : Slots m n) (i : Fin m) : Mat n := unitWire (s i)

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
theorem linear_expansion (L : Mat n →ₗ[ℂ] Matrix b a ℂ) (Z : Mat n) :
    (∑ s, choiKet Z s • L (unitWire s)) = L Z := by
  have he : ∑ s, choiKet Z s • unitWire s = Z := by
    ext i j
    simp [Fintype.sum_prod_type,Matrix.sum_apply,unitWire,Matrix.single_apply,choiKet,
      ite_and]
  simp only [← map_smul,← map_sum]
  exact congrArg L he

omit [Fintype n] [DecidableEq n] in
theorem product_cons (Q : Fin (m+1) → Mat n) (s : n × n) (u : Slots m n) :
    product Q (consSlot s u) = choiKet (Q 0) s * product (Fin.tail Q) u := by
  simp only [product,Fin.prod_univ_succ,consSlot,Fin.cons_zero,Fin.cons_succ,Fin.tail]

omit [Fintype n] in
theorem tuple_cons (s : n × n) (u : Slots m n) :
    tuple (consSlot s u) 0 = unitWire s ∧
      Fin.tail (tuple (consSlot s u)) = tuple u := by
  constructor
  · rfl
  funext i
  simp only [tuple,Fin.tail,consSlot,Fin.cons_succ]

omit [DecidableEq b] in
theorem expansion (hr : Runs n b budget R) (Q : Fin m → Mat n) (x : ω) :
    (∑ s, product Q s • R (tuple s) x) = R Q x := by
  induction hr with
  | @finish a ω _ _ _ L _ =>
    rw [← (Fin.consEquiv (fun _ : Fin 1 => n × n)).sum_comp,Fintype.sum_prod_type]
    simpa only [Fin.consEquiv_apply,Fintype.sum_unique,last,product,Fin.prod_univ_one,tuple,
      Fin.cons_zero] using linear_expansion (L x) (Q 0)
  | @step a d ω _ _ _ _ _ η _ m L R hd hL hR ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => n × n)).sum_comp,Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,prepend]
    change (∑ s, ∑ u, product Q (consSlot s u) • (R x.1
      (Fin.tail (tuple (consSlot s u))) x.2 * L x.1 (tuple (consSlot s u) 0))) =
        R x.1 (Fin.tail Q) x.2 * L x.1 (Q 0)
    simp only [product_cons,(tuple_cons _ _).1,(tuple_cons _ _).2,mul_smul,
      ← Matrix.smul_mul,← Finset.smul_sum,← Matrix.sum_mul,ih]
    simp only [Matrix.smul_mul,← Matrix.mul_smul,← Matrix.mul_sum,linear_expansion]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.linear_expansion
#print axioms QuantumLearning.Reset.Output.product_cons
#print axioms QuantumLearning.Reset.Output.expansion
