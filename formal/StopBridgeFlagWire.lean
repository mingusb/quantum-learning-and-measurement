import StopBridgeBellPlan
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

variable {P R : Mat (D × D) → ℝ}

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}


def route : Aux D ≃ D × Bool where
  toFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  invFun := fun x => if x.2 then Sum.inr x.1 else Sum.inl x.1
  left_inv x := by cases x <;> rfl
  right_inv x := by obtain ⟨i,_|_⟩ := x <;> rfl

def wire (D : Type) [DecidableEq D] : Matrix (D × Bool) (Aux D) ℂ :=
  Matrix.of fun i j => if i = route j then 1 else 0

theorem wire_unit : (wire D)ᴴ * wire D = 1 := by
  ext i j : 1
  simp [wire,Matrix.mul_apply,Matrix.one_apply,eq_comm]

theorem unit_wire : wire D * (wire D)ᴴ = 1 := by
  ext i j : 1
  rw [Matrix.mul_apply]
  conv_lhs => rw [← (route (D := D)).symm.sum_comp]
  simp [wire,Matrix.one_apply]

theorem wire_channel (K : Mat D) :
    extended Bool K * wire D = wire D * flagged K := by
  ext i j : 1
  rw [Matrix.mul_apply,Matrix.mul_apply]
  conv_rhs => rw [← (route (D := D)).symm.sum_comp]
  obtain ⟨i,_|_⟩ := i <;> cases j <;>
    simp [wire,extended,flagged,route,Matrix.one_apply,Fintype.sum_prod_type]

#print axioms wire_unit
#print axioms unit_wire
#print axioms wire_channel
end Build
end Cuts
end Phase.Certification.Integrated
