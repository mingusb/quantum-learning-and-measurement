import StopBridgeOrderedClass
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}

open Declared
variable {I J : Type} [DecidableEq α] {S : Set (List I)} {B₀ : Blocks I E}
  {ρ : J → E} {X : E → Mat α} {P : Ω → E → ℝ}
variable {C₀ : Blocks I Time} {P₀ : Ω → Time → ℝ} {c : I → ℝ}
open Filter Topology
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
namespace Menu
open WordFamily Exclusive
variable [FiniteDimensional ℝ E] {m : Menu E} {s₀ : Segment E} {σ : I → Segment E}
variable {i : I}
namespace Ordered
open Phase.MemorySchedule.Capacity
variable {γ : Type} [Fintype γ] [DecidableEq γ] [DecidableEq β] {a : Gate E} {k₀ : ℕ}
open Phase.UnitaryMemory
open QuantumLearning.CombFactor (traceOut foldSub traceOut_smul traceOut_one)
variable {δ R : Type} [Fintype δ] [DecidableEq δ] [Fintype R] [DecidableEq R]
def stack (α : Type) [DecidableEq α] (U : Mat δ) : Matrix (Entry δ α) α ℂ :=
  Matrix.of fun z j => if z.2 = j then choiKet U z.1 else 0

omit [DecidableEq δ] [Fintype δ] in
theorem stack_matrix (U : Mat δ) (Z : Mat α) :
    stack α U * Z * (stack α U)ᴴ = MemorySchedule.Capacity.source U Z := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [Matrix.mul_apply,stack,Matrix.conjTranspose_apply,ite_mul,Matrix.vecMulVec_apply,apply_ite,
    MemorySchedule.Capacity.source,choiOp,Matrix.kroneckerMap_apply]
  ring

omit [DecidableEq δ] [Fintype β] [DecidableEq β] in
theorem plug_stack (T : Matrix β (Entry δ α) ℂ) (U : Mat δ) :
    T * stack α U = plug T U := by
  ext i j
  simp [Matrix.mul_apply,stack,Fintype.sum_prod_type,mul_ite,plug]

omit [DecidableEq δ] [Fintype β] [DecidableEq β] in
theorem feed (V : Matrix (δ × R) α ℂ) (T : Matrix β (δ × R) ℂ) (U : Mat δ) (Z : Mat α) :
    link V T * MemorySchedule.Capacity.source U Z * (link V T)ᴴ =
      (T * (channelTail U * V) : Matrix β α ℂ) * Z * (T * (channelTail U * V) : Matrix β α ℂ)ᴴ := by
  rw [← stack_matrix,← link_plug,← plug_stack,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

#print axioms stack_matrix
#print axioms plug_stack
#print axioms feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
