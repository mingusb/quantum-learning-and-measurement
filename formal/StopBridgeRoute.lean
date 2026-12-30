import StopBridgeNetwork

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

def route (e : B ≃ A) (X : Mat A) := X.submatrix e e

theorem route_stable (e : B ≃ A) : Stable (route e) := by
  let K : Unit → Matrix B A ℂ := fun _ => (1 : Mat A).submatrix e id
  have hk : ∑ i, (K i)ᴴ * K i = 1 := by
    simp only [Fintype.sum_unique,K,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one,
      Matrix.submatrix_mul_equiv,Matrix.one_mul,Matrix.submatrix_id_id]
  have h : route e = channelMap K := by
    funext X
    ext i j
    simp [route,channelMap,K,Matrix.mul_apply,Matrix.one_apply]
  rw [h]
  exact stable_channel hk

abbrev Tape (n : ℕ) (A : Type) := Fin n → A

def front (n : ℕ) (A R : Type) :
    (A × Tape n A × R) ≃ (Tape (n+1) A × R) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (Fin.consEquiv (fun _ => A)) (Equiv.refl R))

def swap (A B R : Type) : (A × B × R) ≃ (B × A × R) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl R)).trans (Equiv.prodAssoc _ _ _))

def back (n : ℕ) (B R : Type) :
    (Tape (n+1) B × R) ≃ (Tape n B × B × R) :=
  (front n B R).symm.trans (swap _ _ _)

def many (n : ℕ) (C : Mat (B × A)) : Mat (Tape n B × Tape n A) :=
  Matrix.of fun i j => ∏ t, C (i.1 t,i.2 t) (j.1 t,j.2 t)

omit [DecidableEq A] [DecidableEq B] [Fintype B] [DecidableEq R] [Fintype R] in
lemma many_succ (n : ℕ) (C : Mat (B × A)) :
    applyWith (R:=R) (many (n+1) C) =
      route (back n B R) ∘ (applyWith (many n C) ∘
        (route (swap (Tape n A) B R) ∘ (applyWith C ∘ route (front n A R)))) := by
  funext X
  ext i j
  let e : Tape n A × A ≃ Tape (n+1) A :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => A)
  simp only [Function.comp_apply,route,applyWith,Matrix.submatrix_apply,Matrix.of_apply]
  rw [← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [many,Matrix.of_apply]
  rw [Fin.prod_univ_succ]
  rw [mul_assoc,mul_left_comm]
  rfl

#print axioms route_stable
#print axioms many_succ
end Phase.Radius
