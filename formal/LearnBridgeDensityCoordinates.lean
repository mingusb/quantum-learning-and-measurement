import LearnBridgeEffectMeasure
import BlockTraceNorm

/-!
# Matrix coordinates of a normal state on the accessible register
-/

open MeasureTheory Finset
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Density
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower
open Probe (Op expect)
open Readout (sendL send_one send_adjoint effect reduced)
open Setting (send)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    (v : Joint E H) (w : Joint F H)

variable (H) in
abbrev Ix := Fin (Module.finrank ℂ H)

variable (H) in
def chart : Mat (Ix H) ≃⋆ₐ[ℂ] Op H :=
  (LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ H)).symm.trans
    { LinearMap.toContinuousLinearMap with
      map_mul' := fun _ _ => rfl
      map_star' := LinearMap.adjoint_toContinuousLinearMap }

def value : Op H →L[ℂ] ℂ := (expect v).comp sendL

def density : Mat (Ix H) := Matrix.of fun i j => value v (chart H (Matrix.single j i 1))

theorem coordinate (A : Mat (Ix H)) :
    (A * density v).trace = value v (chart H A) := by
  have h (i j : Ix H) : Matrix.single i j (A i j) = A i j • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  conv_rhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,map_sum,h,map_smul,smul_eq_mul,
    density,Matrix.of_apply]

theorem trace : (density v).trace = (↑(‖v‖^2):ℂ) := by
  have h := coordinate v 1
  rw [one_mul,map_one] at h
  rw [h]
  change inner ℂ v (send (1:Op H) v) = _
  rw [send_one]
  exact Probe.expect_one v

theorem pair_reduced (A : Mat (Ix H)) :
    Block.Lower.pair A (density v) = reduced v (chart H A) := by
  rw [Block.Lower.pair,coordinate]
  rfl

#print axioms coordinate
#print axioms trace
#print axioms pair_reduced

end Density
end QuantumLearning.Control
