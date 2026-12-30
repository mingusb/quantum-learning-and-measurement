import ResetBridgeRenewParallel
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}

def changeRows (T : Operation A B) (g : D → B) : Operation A D where
  aux := T.aux
  finite := inferInstance
  op p := (T.op p).submatrix g id

omit [DecidableEq A] [Fintype B] [Fintype D] in
theorem changeRows_push (T : Operation A B) (g : D → B) (X : Mat A) :
    (changeRows T g).push X = (T.push X).submatrix g g := by
  ext i j
  simp only [Operation.push,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
    changeRows,submatrix_apply,id_eq]
  rfl

def positions (t : Fin m) : Fin (duration t) ≃ ↥(Finset.Iic t) where
  toFun i := ⟨⟨i.val,lt_of_lt_of_le i.isLt (duration_le t)⟩,
    Finset.mem_Iic.mpr (show i.val ≤ t.val from Nat.lt_succ_iff.mp i.isLt)⟩
  invFun j := ⟨j.val.val,Nat.lt_succ_iff.mpr (show j.val ≤ t from Finset.mem_Iic.mp j.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev visits (m : ℕ) := fun _ : Fin m => Bool
abbrev Row (t : Fin m) := GatePair.Prefix (visits m) t

def field (t : Fin m) (a : Row t) (i : Fin (duration t)) := a (positions t i)

lemma align (X : Fin m → Mat Bit) (t : Fin m) :
    (tensor (fun i : Fin (duration t) => X (positions t i))).submatrix (field t) (field t) =
      GatePair.product (n := visits m) X t := by
  ext i j
  exact Fintype.prod_equiv (positions t)
    (fun k => X (positions t k) (field t i k) (field t j k))
    (fun k => X k (i k) (j k)) (fun _ => rfl)

def spliceOp (T : Operation A Bit) (t : Fin m) : Operation (Fin (duration t) → A) (Row t) :=
  changeRows (parallel T (duration t)) (field t)

omit [DecidableEq A] in
theorem spliceOp_push (T : Operation A Bit) (X : ℕ → Mat A) (t : Fin m) :
    (spliceOp T t).push (Dyadic.tape (duration t) X) =
      GatePair.product (n := visits m) (fun i => T.push (X i)) t := by
  rw [spliceOp,Dyadic.tape,changeRows_push,parallel_push]
  exact align (fun i => T.push (X i)) t

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.changeRows_push
#print axioms QuantumLearning.Reset.Renewal.align
#print axioms QuantumLearning.Reset.Renewal.spliceOp_push
