import StopBridgeArcRisk
import CertFiniteDesign
import CertLowerMoment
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

def turn (u : Col D) (z : ℂ) := (1:Mat D) + (z-1) • project u

def extended (E : Type) [DecidableEq E] (A : Mat D) := A ⊗ₖ (1:Mat E)

def projection (E : Type) [DecidableEq E] (u : Col D) := extended E (project u)

def compression (W : Matrix (D × E) B ℂ) (u : Col D) :=
  Wᴴ * projection E u * W

omit [Fintype D] in
theorem turn_one (u : Col D) : turn u 1 = 1 := by simp [turn]

omit [Fintype D] [DecidableEq D] [Fintype E] in
theorem extended_adjoint (A : Mat D) : (extended E A)ᴴ = extended E Aᴴ := by
  rw [extended,conjTranspose_kronecker,conjTranspose_one]
  rfl

omit [DecidableEq D] in
theorem extended_product (A B : Mat D) :
    extended E A * extended E B = extended E (A * B) := by
  rw [extended,extended,← mul_kronecker_mul,Matrix.mul_one]
  rfl

omit [Fintype D] [Fintype E] in
theorem extended_turn (u : Col D) (z : ℂ) :
    extended E (turn u z) = 1 + (z-1) • projection E u := by
  rw [turn,extended,add_kronecker,smul_kronecker,one_kronecker_one]
  rfl

omit [Fintype D] [DecidableEq D] [Fintype E] in
theorem projection_adjoint (u : Col D) :
    (projection E u)ᴴ = projection E u := by
  rw [projection,extended_adjoint,project_hermitian]

omit [DecidableEq D] in
theorem projection_square (hu : weight u = 1) :
    projection E u * projection E u = projection E u := by
  rw [projection,extended_product,project_idem hu]

omit [DecidableEq D] [DecidableEq B] [Fintype B] in
theorem compression_adjoint (W : Matrix (D × E) B ℂ) (u : Col D) :
    (compression W u)ᴴ = compression W u := by
  rw [compression,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    projection_adjoint,Matrix.mul_assoc]

omit [DecidableEq D] [DecidableEq B] in
theorem compression_pair (W : Matrix (D × E) B ℂ) (u : Col D) (a b : Col B) :
    pair a (compression W u * b) = pair (W*a) (projection E u * (W*b)) := by
  rw [pair_act,compression,Matrix.mul_assoc,Matrix.mul_assoc]

omit [DecidableEq D] [DecidableEq B] in
theorem compression_weight (W : Matrix (D × E) B ℂ) (hu : weight u = 1) (a : Col B) :
    pair a (compression W u * a) = (weight (projection E u * (W*a)) : ℂ) := by
  rw [compression_pair,← pair_self,pair_act (projection E u),projection_adjoint,
    ← Matrix.mul_assoc (projection E u) (projection E u),projection_square hu]

#print axioms extended_turn
#print axioms compression_adjoint
#print axioms compression_pair
#print axioms compression_weight
end Cuts
end Phase.Certification.Integrated
