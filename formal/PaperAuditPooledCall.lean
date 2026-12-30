import PaperAuditPooledControlled

/-!
# The single-call inequality from the mean of the four rotations
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
abbrev coin := carryWire uniform
abbrev oracle := select (id : Label → Label)

lemma coin_projector : Projector coin := by
  constructor
  · rw [coin,carryWire,conjTranspose_kronecker,conjTranspose_one,flat.herm]
  rw [coin,carryWire,← mul_kronecker_mul,flat.idem,Matrix.one_mul]

lemma mean : coin * oracle * coin = a • coin := by
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have hu (g : Label) :
      ∑ k : D, (coin * oracle) (x,i) (g,k) * coin (g,k) (y,j) = (1/16:ℂ) * gate g i j := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [coin,oracle,propagate]
      simp [uniform,carryWire]
      ring
    intro k _ hk
    simp [coin,carryWire,hk]
  simp_rw [hu,← Finset.mul_sum,← Matrix.sum_apply,gate_mean]
  simp only [Matrix.smul_apply,coin,carryWire,uniform,of_apply,kroneckerMap_apply,
    smul_eq_mul,Complex.real_smul]
  push_cast
  ring
variable {Z : Type} [Fintype Z] {P Q : Mat Z} {α u s t : ℝ}
variable [DecidableEq Z]

theorem conjugate {V : Mat Z} (hp : Projector P) (hv : Vᴴ * V = 1) :
    Projector (Vᴴ * P * V) := by
  constructor
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hp.herm,Matrix.mul_assoc]
  have he : V * Vᴴ = 1 := mul_eq_one_comm.mp hv
  calc
    _ = Vᴴ * (P * ((V * Vᴴ) * P)) * V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [he,Matrix.one_mul,hp.idem]

omit [DecidableEq Z] in
theorem compression {V : Mat Z} (hp : Projector P) (he : P*V*P = α • P) :
    P * (Vᴴ * P * V) * P = α^2 • P := by
  have hr := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_mul,hp.herm,← Matrix.mul_assoc,
    conjTranspose_smul,star_trivial,hp.herm] at hr
  calc
    _ = P * Vᴴ * (P * P) * V * P := by rw [hp.idem]; simp only [Matrix.mul_assoc]
    _ = (P * Vᴴ * P) * (P * V * P) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [he,hr,Matrix.smul_mul,Matrix.mul_smul,hp.idem,smul_smul,sq]

omit [DecidableEq Z] [Fintype Z] in
lemma wire_sub (A B : Mat Z) : (A-B) ⊗ₖ (1:Mat D) = A ⊗ₖ (1:Mat D) - B ⊗ₖ (1:Mat D) := by
  ext
  simp only [kroneckerMap_apply,Matrix.sub_apply,sub_mul]

lemma wire_charge (k : ℕ) : carryWire (value k) = charge coin k := by
  rw [value,charge,carryWire,wire_sub,smul_kronecker,smul_kronecker,one_kronecker_one]
  rfl

lemma pull {V : Mat Z} (P : Mat Z) (hv : Vᴴ * V = 1) (k : ℕ) :
    Vᴴ * charge P k * V = charge (Vᴴ * P * V) k := by
  simp only [charge,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,hv]

theorem one_call (k : ℕ) :
    clean • (oracleᴴ * carryWire (value (k+1)) * oracle) ≤ carryWire (value k) := by
  have ho : oracleᴴ * oracle = 1 := isometry _
  rw [wire_charge,wire_charge,pull _ ho]
  exact next_charge coin_projector (conjugate coin_projector ho)
    (compression coin_projector mean) k

#print axioms mean
#print axioms compression
#print axioms one_call
end QuantumLearning.GateTetra.Pooled
