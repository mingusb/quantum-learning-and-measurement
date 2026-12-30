import PaperAuditPooledMillion

/-!
# A qutrit query on an arbitrary shared memory
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {n : ℕ} {M L J : Type} [Fintype M] [Fintype L] [Fintype J]

/-- Each row contains unnormalized amplitudes of the laboratory, including
any environment. Rows are indexed by the true list, not by a register to
which the laboratory has access. -/
abbrev State (n : ℕ) (M : Type) := Matrix (Answers n) M ℂ

def gram (ψ : State n M) : Mat (Answers n) := ψ * ψᴴ
lemma positive (ψ : State n M) : (gram ψ).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

def rows (ψ : State n (D × M)) : Matrix (Answers n × D) M ℂ :=
  Matrix.of fun p m => ψ p.1 (p.2,m)

def block (ψ : State n (D × M)) := rows ψ * (rows ψ)ᴴ

lemma block_positive (ψ : State n (D × M)) : (block ψ).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

lemma gram_reduce (ψ : State n (D × M)) : reduce (block ψ) = gram ψ := by
  ext x y
  simp only [reduce,gram,block,Matrix.mul_apply,conjTranspose_apply,
    rows,of_apply,Fintype.sum_prod_type]

def applyGate (i : Fin n) (ψ : State n (D × M)) : State n (D × M) :=
  Matrix.of fun x y => ∑ k, gate (x i) y.1 k * ψ x (k,y.2)

omit [Fintype M] in
lemma rows_apply (i : Fin n) (ψ : State n (D × M)) :
    rows (applyGate i ψ) = select (address i) * rows ψ := by
  ext ⟨x,d⟩ m
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp [rows,select,applyGate,address]
  intro y _ hy
  simp [select,Ne.symm hy]

lemma physical_call (i : Fin n) (ψ : State n (D × M)) :
    gram (applyGate i ψ) = delivered (address i) (block ψ) := by
  rw [← gram_reduce,block,rows_apply,conjTranspose_mul,delivered,block]
  simp only [Matrix.mul_assoc]

#print axioms gram_reduce
#print axioms rows_apply
#print axioms physical_call
end QuantumLearning.GateTetra.Pooled
