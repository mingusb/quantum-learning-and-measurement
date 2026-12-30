import GateTetraCircuit

/-!
# A swap and reflection between two calls
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def turnInt (i j : Port) : ℤ :=
  (if i.1 = i.2 ∧ j.1 = j.2 then 2 else 0) - if i.swap = j then 3 else 0

def step : Mat Port := Matrix.of fun i j => (turnInt i j:ℂ)/3

def f : ℝ := Real.sqrt (1/3)
def bell := (f:ℂ) • (1:Mat D)
def wire := step * prepare bell

lemma f_sq : f^2 = 1/3 := Real.sq_sqrt (by norm_num)
lemma f_sq_complex : (f:ℂ)^2 = 1/3 := by rw [← Complex.ofReal_pow,f_sq]; norm_num

lemma bell_norm : (bellᴴ * bell).trace = 1 := by
  simp only [bell,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_one,
    Matrix.smul_mul,Matrix.one_mul,trace_smul,trace_one,smul_eq_mul,D,Fintype.card_fin]
  push_cast
  linear_combination 3 * f_sq_complex

lemma step_unitary : stepᴴ * step = 1 := by
  have hh : ∀ i j : Port, (∑ k, turnInt k i * turnInt k j) = if i = j then 9 else 0 := by
    decide +kernel
  ext i j
  simp only [Matrix.mul_apply,step,conjTranspose_apply,of_apply,Complex.star_def,
    map_div₀,map_intCast,map_ofNat,div_mul_div_comm,← Finset.sum_div,← Int.cast_mul,
    ← Int.cast_sum,hh,Matrix.one_apply]
  split <;> norm_num

lemma wire_eq : wire = (f:ℂ) • step := by
  have he : prepare bell = (f:ℂ) • (1:Mat Port) := by
    rw [prepare,bell,kronecker_smul,one_kronecker_one]
  rw [wire,he,Matrix.mul_smul,Matrix.mul_one]

lemma chain_product (A : Mat Port) (X Y : Mat D) (i r : D) :
    ((chain A) *ᵥ product X Y) (i,r) =
    ∑ q : D, Y i q * (A *ᵥ choiKet X) (q,r) := by
  simp only [mulVec,dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · apply Finset.sum_congr rfl
    intro k _
    simp [chain,product,choiKet]
    ring
  intro u _ hu
  simp [chain,Ne.symm hu]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.f_sq
#print axioms QuantumLearning.GateTetra.f_sq_complex
#print axioms QuantumLearning.GateTetra.bell_norm
#print axioms QuantumLearning.GateTetra.step_unitary
#print axioms QuantumLearning.GateTetra.wire_eq
#print axioms QuantumLearning.GateTetra.chain_product

