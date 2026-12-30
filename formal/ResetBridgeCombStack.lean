import ResetBridgeCombBell
import ResetBridgeUnmeasured

/-!
# Stack the Kraus operators of a quantum instrument and match its total effect
-/

open Matrix Phase Phase.Metrology QuantumLearning.CombFactor
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker ComplexConjugate

noncomputable section
namespace QuantumLearning.Reset.Ports

variable {P : List Port} {p : Port} {X : Sq P ℂ}

open QuantumLearning.Block.Last

variable {n k Ω : Type} [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k] [Fintype Ω]
  {K W : Ω → k × n → Matrix k n ℂ} {L : Mat n}
  {φ : Ω → Mat n →ₗ[ℂ] Mat k}


def sumEffect (K : Ω → k × n → Matrix k n ℂ) :=
  ∑ y, ∑ z, (K y z)ᴴ * K y z

def stack (K : Ω → k × n → Matrix k n ℂ) : Matrix ((Ω × k × k) × n) n ℂ :=
  Matrix.of fun i j => K i.1.1 (i.1.2.1,i.2) i.1.2.2 j

def unstack (U : Matrix ((Ω × k × k) × n) n ℂ) (y : Ω) (z : k × n) : Matrix k n ℂ :=
  Matrix.of fun i j => U ((y,z.1,i),z.2) j

omit [DecidableEq n] [DecidableEq k] in
theorem stack_gram (K : Ω → k × n → Matrix k n ℂ) :
    (stack K)ᴴ * stack K = sumEffect K := by
  ext i j
  simp only [stack,sumEffect,Matrix.mul_apply,Matrix.sum_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,of_apply]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq k] [Fintype k] [Fintype Ω] in
theorem pad {D : Type} [Fintype D] [Nonempty D] :
    ∃ R : Matrix (D × n) n ℂ, Isometric R := by
  classical
  let d := Classical.arbitrary D
  let R : Matrix (D × n) n ℂ := Matrix.of fun i j => if i = (d,j) then 1 else 0
  refine ⟨R,?_⟩
  unfold Isometric
  ext i j
  simp [R,Matrix.mul_apply,Matrix.one_apply,eq_comm]

omit [Fintype Ω] [Fintype k] [DecidableEq k] [DecidableEq n] in
lemma stack_mul (U : Matrix ((Ω × k × k) × n) n ℂ) (L : Mat n) (y : Ω) (z : k × n) :
    unstack U y z * L = unstack (U*L) y z := by
  ext i j
  rfl

theorem extend [Nonempty Ω] [Nonempty k] (he : Lᴴ * L = sumEffect K) :
    ∃ W : Ω → k × n → Matrix k n ℂ, sumEffect W = 1 ∧
      ∀ y z, W y z * L = K y z := by
  classical
  obtain ⟨R,hr⟩ := pad (D:=Ω × k × k) (n:=n)
  obtain ⟨U,hu,he'⟩ := gramIsoEmbedding L (stack K) R hr (he.trans (stack_gram _).symm)
  refine ⟨unstack U,?_,?_⟩
  · rw [← stack_gram]
    exact hu
  · intro y z
    rw [stack_mul,he']
    rfl

end QuantumLearning.Reset.Ports

#print axioms QuantumLearning.Reset.Ports.stack_gram
#print axioms QuantumLearning.Reset.Ports.extend
