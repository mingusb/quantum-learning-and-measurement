import GatePairQubit

/-!
# Product and direct-sum state pairs

The first operation combines a fresh block with an isolated archive.
The second implements a classical label by orthogonal summands.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {n q : Type} [Fintype n] [Fintype q]

def labels (x y : Ket n) (s : Bool) := if s then y else x

def join (x : Ket n) (y : Ket q) : Ket (n ⊕ q) :=
  WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)

def tensorKet (x : Ket n) (y : Ket q) : Ket (n × q) :=
  WithLp.toLp 2 (fun ij => x ij.1 * y ij.2)

theorem join_inner (x y : Ket n) (u v : Ket q) :
    ⟪join x u,join y v⟫_ℂ = ⟪x,y⟫_ℂ + ⟪u,v⟫_ℂ := by
  simp [join, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]

theorem tensor_inner (x y : Ket n) (u v : Ket q) :
    ⟪tensorKet x u,tensorKet y v⟫_ℂ = ⟪x,y⟫_ℂ * ⟪u,v⟫_ℂ := by
  simp only [tensorKet,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
    Pi.star_apply, Fintype.sum_prod_type, star_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem act_tensor [DecidableEq q] (F : Mat n) (x : Ket n) (y : Ket q) :
    act (F ⊗ₖ (1 : Mat q)) (tensorKet x y) = tensorKet (act F x) y := by
  ext ⟨i,j⟩
  simp [act,tensorKet,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.one_apply, Finset.sum_mul, mul_assoc]

/-- Reading the first factor after discarding a unit environment. -/
theorem read_tensor [DecidableEq q] (F : Mat n) (x : Ket n) {y : Ket q} (hy : ‖y‖ = 1) :
    ⟪tensorKet x y,act (F ⊗ₖ (1 : Mat q)) (tensorKet x y)⟫_ℂ = ⟪x,act F x⟫_ℂ := by
  rw [act_tensor, tensor_inner, self y, hy, one_pow, Complex.ofReal_one, mul_one]

namespace Gram

variable {G P Q : Gram} {v : Bool → Ket n} {w : Bool → Ket q}

def schur (P Q : Gram) : Gram :=
  ⟨P.a*Q.a,P.b*Q.b,P.c*Q.c,mul_nonneg P.ha Q.ha,mul_nonneg P.hb Q.hb,
    mul_nonneg P.hc Q.hc,by
      rw [mul_pow]
      exact (mul_le_mul P.bound Q.bound (sq_nonneg _) (mul_nonneg P.ha P.hb)).trans_eq (by ring)⟩

theorem Realizes.schur (hp : P.Realizes v) (hq : Q.Realizes w) :
    (P.schur Q).Realizes (fun i => tensorKet (v i) (w i)) := by
  intro i j
  rw [tensor_inner,hp i j,hq i j]
  cases i <;> cases j <;> simp [entry,Gram.schur]

theorem Split.joined (h : G.Split P Q) (hp : P.Realizes v) (hq : Q.Realizes w) :
    G.Realizes (fun i => join (v i) (w i)) := by
  intro i j
  rw [join_inner,hp i j,hq i j]
  cases i <;> cases j <;> simp [entry,h.left,h.right,h.cross]

/-- A common isometry followed by a readout of the summand index
performs the split, even when one summand vanishes. -/
theorem Split.instrument (h : G.Split P Q) :
    ∃ R : Matrix (Bool ⊕ Bool) Bool ℂ, Rᴴ * R = 1 ∧
      ∀ i, act R (G.state i) = join (P.state i) (Q.state i) :=
  G.code.encode (h.joined P.code Q.code) ⟨Sum.inl,Sum.inl_injective⟩

end Gram

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.tensor_inner
#print axioms QuantumLearning.GatePair.read_tensor
#print axioms QuantumLearning.GatePair.Gram.Realizes.schur
#print axioms QuantumLearning.GatePair.Gram.Split.instrument
