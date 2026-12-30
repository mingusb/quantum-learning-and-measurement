import FisherThirty

/-!
# Independent process tensors with unrelated local dimensions
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

open Phase.Metrology


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
variable {X Y Z D U W : ∀ i, Mat (n i)}

/-- Site i uses the basis n i. No common dimension or parameter dependence. -/
def tensor (X : ∀ i, Mat (n i)) : Mat (∀ i, n i) :=
  Matrix.of fun x y => ∏ i, X i (x i) (y i)

omit [DecidableEq ι] in
theorem tensor_apply (X : ∀ i, Mat (n i)) (x y : ∀ i, n i) :
    tensor X x y = ∏ i, X i (x i) (y i) := rfl

omit [DecidableEq ι] in
theorem tensor_adj (X : ∀ i, Mat (n i)) : (tensor X)ᴴ = tensor (fun i => (X i)ᴴ) := by
  ext a b
  simp [tensor_apply]

omit [DecidableEq ι] in
theorem tensor_smul (a : ι → ℝ) (X : ∀ i, Mat (n i)) :
    tensor (fun i => a i • X i) = (∏ i, a i) • tensor X := by
  ext x y
  simp [tensor_apply,Complex.real_smul,Finset.prod_mul_distrib]

def slot (X : ∀ i, Mat (n i)) (i : ι) (A : Mat (n i)) :=
  tensor (Function.update X i A)

theorem slot_apply (X : ∀ i, Mat (n i)) (i : ι) (A : Mat (n i)) (x y : ∀ i, n i) :
    slot X i A x y = A (x i) (y i) * ∏ j ∈ Finset.univ.erase i, X j (x j) (y j) := by
  rw [slot,tensor_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

def tangent (X D : ∀ i, Mat (n i)) : Mat (∀ i, n i) := ∑ i, slot X i (D i)

variable [∀ i, Fintype (n i)]

theorem tensor_mul (X Y : ∀ i, Mat (n i)) :
    tensor X * tensor Y = tensor (fun i => X i * Y i) := by
  ext x y
  simp only [Matrix.mul_apply,tensor_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := n) (fun i a => X i (x i) a * Y i a (y i))).symm

theorem tensor_trace (X : ∀ i, Mat (n i)) :
    (tensor X).trace = ∏ i, (X i).trace := by
  simp only [trace,diag_apply,tensor_apply]
  exact (Fintype.prod_sum (κ := n) (fun i a => X i a a)).symm

theorem tensor_pair (X Y : ∀ i, Mat (n i)) :
    (tensor X * tensor Y).trace = ∏ i, (X i * Y i).trace := by
  rw [tensor_mul,tensor_trace]

variable [∀ i, DecidableEq (n i)]

theorem tensor_psd (hp : ∀ i, (X i).PosSemidef) : (tensor X).PosSemidef := by
  choose B hb using fun i => CStarAlgebra.nonneg_iff_eq_mul_star_self.mp (hp i).nonneg
  have he : tensor X = tensor B * (tensor B)ᴴ := by
    rw [tensor_adj,tensor_mul]
    exact congrArg tensor (funext fun i => by simpa only [star_eq_conjTranspose] using hb i)
  rw [he]
  exact posSemidef_self_mul_conjTranspose _

theorem block_psd {A B : ∀ i, Mat (n i)}
    (h : ∀ i, (fromBlocks (A i) (Z i) (Z i)ᴴ (B i)).PosSemidef) :
    (fromBlocks (tensor A) (tensor Z) (tensor Z)ᴴ (tensor B)).PosSemidef := by
  let e : ((∀ i, n i) ⊕ (∀ i, n i)) → (∀ i, n i ⊕ n i) :=
    Sum.elim (fun x i => Sum.inl (x i)) (fun x i => Sum.inr (x i))
  rw [tensor_adj]
  convert (tensor_psd h).submatrix e using 1
  ext (x|x) (y|y) <;> rfl

abbrev Spaces (n : ι → Type) := ∀ i, Submodule ℝ (Mat (n i))

def normalized (V : Spaces n) (T : Mat (∀ i, n i)) : Prop :=
  ∀ Y : ∀ i, Mat (n i), (∀ i, proc (V i) (Y i)) → (T * tensor Y).trace = 1

def joint (V : Spaces n) (H K : Mat (∀ i, n i)) : Prop :=
  H.PosSemidef ∧ K.PosSemidef ∧ normalized V (H+K)

def fisher {Ω : Type} [Fintype Ω] (H : Ω → Mat (∀ i, n i)) (X D : ∀ i, Mat (n i)) :=
  ∑ y, rp (H y) (tangent X D)^2 / rp (H y) (tensor X)

def jAll (V : Spaces n) (X D : ∀ i, Mat (n i)) : ℝ :=
  sSup {v | ∃ (l : ℕ) (E : Fin l → Mat (∀ i, n i)), (∀ y, (E y).PosSemidef) ∧
    normalized V (∑ y, E y) ∧ v = fisher E X D}

def tAll (V : Spaces n) (X Y : ∀ i, Mat (n i)) : ℝ :=
  sSup {v | ∃ H K, joint V H K ∧ v = |rp H (tensor Y) - rp H (tensor X)|}

end Phase.Stream

#print axioms Phase.Stream.tensor_mul
#print axioms Phase.Stream.tensor_pair
#print axioms Phase.Stream.tensor_psd
#print axioms Phase.Stream.block_psd

