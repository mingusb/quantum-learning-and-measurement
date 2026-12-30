import StopBridgeFlowValid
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
variable {L : I → Type} [∀ i, Fintype (L i)]
  {Y' : I → Type} [∀ i, Fintype (Y' i)]
  {R' : ∀ i, Matrix (L i) B ℂ}
namespace Flow
variable {G : ∀ i, Flow D (L i) (Y' i)} {F : Flow D B Y} {M : Matrix Y B ℂ}

omit [Fintype D] [DecidableEq B] [∀ i, Fintype (L i)] in
theorem cost_branch (G : ∀ i, Flow D (L i) (Y' i)) (R : ∀ i, Matrix (L i) B ℂ) (a : Col B) :
    (branch R G).cost a = ∑ i, (G i).cost (R i * a) := by
  simp only [cost,calls,branch,squareLaw,Fintype.sum_sigma]

omit [Fintype D] [DecidableEq B] [∀ i, Fintype (L i)] in
theorem energy_branch (G : ∀ i, Flow D (L i) (Y' i)) (R : ∀ i, Matrix (L i) B ℂ)
    (q : X → ℝ) (v : X → Col D) (z : ℂ) (a : Col B) (b : X → Col B) :
    (branch R G).energy q v z a b =
      ∑ i, (G i).energy q v z (R i*a) (fun x => R i*b x) := by
  simp only [energy,branch,Fintype.sum_sigma,Finset.mul_sum]
  rw [sum_comm]

variable {F' : Flow D (D × E) Y}

theorem cost_next (hf : Valid F') (hw : Wᴴ * W = 1) (a : Col B) :
    (next W F').cost a = weight a + F'.cost (W*a) := by
  simp only [cost,calls,next,squareLaw,extended,one_kronecker_one,Matrix.one_mul,
    Nat.cast_add,Nat.cast_one,mul_add,mul_one,sum_add_distrib]
  rw [hf.unitary_sum (by simp),weight_isometry hw,add_comm]

omit [DecidableEq B] in
theorem energy_next (W : Matrix (D × E) B ℂ) (F' : Flow D (D × E) Y)
    (q : X → ℝ) (v : X → Col D) (z : ℂ) (a : Col B) (b : X → Col B) :
    (next W F').energy q v z a b =
      F'.energy q v z (W*a) (update W v z b) := by
  simp only [energy,next,extended,one_kronecker_one,Matrix.one_mul,update]

#print axioms cost_branch
#print axioms energy_branch
#print axioms cost_next
#print axioms energy_next
end Flow
end Cuts
end Phase.Certification.Integrated
