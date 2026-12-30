import StopBridgeAxesLower
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

variable {d q : Type} [Fintype d] [Fintype q] {p r m : ℕ}

/-- A purification, real-Gram estimator vectors and their sensor overlaps
give a feasible one-input test. -/
theorem pure_feasible (A : Option (Fin p) → Mat d) (B : Matrix d q ℂ)
    (z : Fin r → Ket (d × q)) {G : Matrix (Fin r) (Fin p) ℝ} {V : Matrix (Fin r) (Fin r) ℝ}
    (ht : (B * Bᴴ).trace = 1)
    (hz : ∀ a b, ⟪z a,z b⟫_ℂ = (V a b : ℂ))
    (h0 : ∀ a, ⟪z a,pureKet B (A none)⟫_ℂ = 0)
    (hg : ∀ a i, 2*(m:ℝ)*(⟪z a,pureKet B (A (some i))⟫_ℂ).re = G a i) :
    ∃ L, Feasible m A G V (B * Bᴴ) L := by
  let L := Matrix.of fun a i => ⟪z a,pureKet B (A i)⟫_ℂ
  have hb := Matrix.posSemidef_conjTranspose_mul_self Bᴴ
  rw [Matrix.conjTranspose_conjTranspose] at hb
  refine ⟨L,hb,ht,?_,h0,hg⟩
  let Z := pureColumns (Sum.elim z (fun i => pureKet B (A i)))
  convert Matrix.posSemidef_conjTranspose_mul_self Z using 1
  ext (a|a) (i|i) <;> rw [show Z = _ from rfl,pureColumns_gram]
  · exact (hz a i).symm
  · rfl
  · change conj ⟪z i,pureKet B (A a)⟫_ℂ = ⟪pureKet B (A a),z i⟫_ℂ
    rw [inner_conj_symm]
  · exact (pureKet_inner _ _ _).symm

variable [DecidableEq d] [DecidableEq q]

theorem unit_coordinate (i : d) (j : q) (X : Matrix d q ℂ) :
    ⟪pureVec (Matrix.single i j 1),pureVec X⟫_ℂ = X i j := by
  rw [pureVec_inner]
  simp [Matrix.trace,Matrix.mul_apply,Matrix.single_apply,ite_and,Finset.sum_ite_irrel]

#print axioms pure_feasible
#print axioms unit_coordinate
end Phase.UnitaryMemory
