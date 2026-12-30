import ResetBridgeRecordGram
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open scoped ENNReal
open QuantumLearning.Control
variable {s : Set Y} {ν : Measure Y}
open QuantumLearning.CombFactor
variable {K : Mat (β × α)} {O : Operation α β}

def back (H : Mat β) : Mat (β × α) →ₗ[ℂ] Mat α where
  toFun K := Matrix.of (fun x y => ∑ j, ∑ i, H i j * K (i,x) (j,y))
  map_add' K L := by
    ext x y
    simp only [of_apply,Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c K := by
    ext x y
    simp only [of_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def forward (X : Mat α) : Mat (β × α) →ₗ[ℂ] Mat β where
  toFun K := Matrix.of (fun i j => ∑ y, ∑ x, X x y * K (j,y) (i,x))
  map_add' K L := by
    ext x y
    simp only [of_apply,Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c K := by
    ext x y
    simp only [of_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq α] [Fintype α] [DecidableEq β] in
theorem back_identity (C : Operation α β) (H : Mat β) :
    back H (dualChoi C) = C.pull H := by
  ext x y
  simp only [back, LinearMap.coe_mk,AddHom.coe_mk,of_apply,dualChoi_apply,
    Operation.pull, Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := C.aux))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem forward_identity (C : Operation α β) (X : Mat α) :
    forward X (dualChoi C) = C.push X := by
  ext i j
  simp only [forward, LinearMap.coe_mk,AddHom.coe_mk,of_apply,dualChoi_apply,
    Operation.push, Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := C.aux))]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.back_identity
#print axioms QuantumLearning.Reset.Reuse.Records.forward_identity
