import StopBridgeStarMaximum
import StopBridgeEmulation
import StopBridgeQuadratures
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

open QuantumLearning.CombFactor
namespace Star
variable {m : ℕ}

def mode (i : Fin p) : Mat (Direction p) :=
  Matrix.single (some i) none 1 - Matrix.single none (some i) 1

def A (p : ℕ) (i : Direction p) : Mat (Direction p) := Option.elim i 1 mode

def U (p : ℕ) : MatrixPath p p := exponential mode

theorem sensor (p : ℕ) : Sensor (U p) (A p) := by
  apply exponential_sensor
  intro i
  simp [mode]

theorem mode_action (i : Fin p) : (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Direction p)) (mode i) = starGenerator ℂ i := by
  ext x a
  change (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Direction p)) (mode i) (WithLp.toLp 2 x.ofLp) a = kick i x a
  rw [Matrix.toEuclideanCLM_toLp,mode,Matrix.sub_mulVec,Matrix.single_mulVec,
    Matrix.single_mulVec]
  cases a <;> simp [kick,Function.update_apply]

theorem pulse_matrix (θ : Params p) : (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Direction p)) (U p θ) = pulse ℂ θ := by
  let +nondep : NormedAlgebra ℚ (Mat (Direction p)) :=
    .restrictScalars ℚ ℂ (Mat (Direction p))
  have hc : Continuous (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Direction p)) :=
    (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Direction p)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv.continuous
  rw [U,exponential,NormedSpace.map_exp _ hc,map_sum,pulse,operatorExp]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← IsScalarTower.algebraMap_smul ℂ,map_smul,mode_action,IsScalarTower.algebraMap_smul]

def trivialWorkspace (p : ℕ) : Matrix (Direction p × Unit) (Direction p) ℂ :=
  Matrix.of fun w i => if w.1 = i then 1 else 0

theorem workspace_iso (p : ℕ) : (trivialWorkspace p)ᴴ * trivialWorkspace p = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.mul_apply,trivialWorkspace,Fintype.sum_prod_type,
    Matrix.one_apply,h,eq_comm]

theorem trivial_gate (X : Mat (Direction p)) : gate (trivialWorkspace p) (U p 0) X = X := by
  ext i j
  rw [gate,(sensor p).nominal,show A p none = 1 from rfl,conjTranspose_one,Matrix.mul_one]
  simp [Matrix.mul_apply,trivialWorkspace,Fintype.sum_prod_type,Matrix.kroneckerMap_apply]

theorem adapted (p : ℕ) : Adapted (controlledGate (trivialWorkspace p) (U p)) 1 := by
  refine ⟨gate_unit (workspace_iso _) ((sensor _).unitary _),fun θ =>
    gate_short (workspace_iso _) ((sensor _).unitary _) ((sensor _).unitary _),?_⟩
  intro i
  refine ⟨_,fun a b => gate_diff (sensor _) _ a b i,?_,?_⟩
  · simp [trivial_gate,A,mode]
  intro a
  by_cases h : i = a <;> simp [trivial_gate,A,mode,Matrix.one_apply,h,eq_comm]

#print axioms sensor
#print axioms pulse_matrix
#print axioms adapted
end Star
end Phase.MemorySchedule
