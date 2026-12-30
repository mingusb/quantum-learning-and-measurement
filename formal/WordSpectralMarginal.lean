import WordSpectralRepetition

/-!
# All output density entries from a purified response
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor QuantumLearning.GatePair Real

variable {m : ℕ} {n q d : Type} [Fintype n] [DecidableEq n] [Fintype q] [Fintype d]
  {U V : Mat n} {A : Matrix q (Slots m n) ℂ}
variable {k : Type} [Fintype k]

def marginal (M : Mat (q × d)) : Mat q :=
  Matrix.of fun i j => ∑ k, M (i,k) (j,k)

def projector (x : Ket q) : Mat q := vecMulVec x.ofLp (star x.ofLp)

omit [Fintype q] in
lemma marginal_tensor (x : Ket q) {z : Ket d} (h : ‖z‖ = 1) :
    marginal (projector (tensorKet x z)) = projector x := by
  have hh := of_norm h
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
    Complex.star_def] at hh
  ext i j
  simp only [marginal,projector,vecMulVec_apply,tensorKet,Matrix.of_apply,WithLp.ofLp_toLp,
    Pi.star_apply,Complex.star_def,map_mul]
  calc
    _ = x i * conj (x j) * ∑ k, z k * conj (z k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hh,mul_one]

lemma marginal_trace (M : Mat (q × d)) : (marginal M).trace = M.trace := by
  simp only [trace,diag_apply,marginal,of_apply,Fintype.sum_prod_type]

def operators (L : d → Matrix q k ℂ) (C : Mat k) := ∑ i, L i * C * (L i)ᴴ

def stack (L : d → Matrix q k ℂ) : Matrix (q × d) k ℂ :=
  Matrix.of fun ij l => L ij.2 ij.1 l

omit [Fintype q] in
lemma stacked (L : d → Matrix q k ℂ) (C : Mat k) :
    marginal (stack L * C * (stack L)ᴴ) = operators L C := by
  ext i j
  simp only [marginal,stack,of_apply,Matrix.mul_apply,conjTranspose_apply,
    operators,Matrix.sum_apply]

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.marginal_tensor
#print axioms QuantumLearning.WordSpectral.marginal_trace
#print axioms QuantumLearning.WordSpectral.stacked

