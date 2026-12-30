import StopBridgeQuantumOutput
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

omit [DecidableEq k] in
theorem right_inverse_iff {M : Matrix h k ℂ} :
    (∃ R : Matrix k h ℂ, M*R = 1) ↔ M.rank = Fintype.card h := by
  constructor
  · rintro ⟨R,hR⟩
    refine (Matrix.rank_le_card_height _).antisymm ?_
    have ht := Matrix.rank_mul_le_left M R
    rwa [hR,Matrix.rank_one] at ht
  intro hh
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mp
  apply (LinearMap.range_eq_top (f:=M.mulVecLin)).mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Matrix.finrank_range_mulVecLin,hh,Module.finrank_pi]

omit [DecidableEq b] [DecidableEq e] [Fintype b] in
theorem choi_output (N : Matrix (b × e) a ℂ) :
    choi (cross N N) =
      ((environment N)ᴴ*environment N)ᵀ.submatrix (Equiv.prodComm a b) (Equiv.prodComm a b) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  exact (cross_to_gram N N y x j i).symm

omit [DecidableEq b] [DecidableEq e] in
theorem choi_rank (N : Matrix (b × e) a ℂ) :
    (choi (cross N N)).rank = (environment N).rank := by
  rw [choi_output,Matrix.rank_submatrix,Matrix.rank_transpose,
    Matrix.rank_conjTranspose_mul_self]

omit [DecidableEq b] in
theorem minimal_iff : Minimal N ↔ (choi (cross N N)).rank = Fintype.card e := by
  rw [choi_rank,Minimal,right_inverse_iff]

omit [DecidableEq b] [DecidableEq e] [DecidableEq a] in
theorem output_trace (N : Matrix (b × e) a ℂ) (X : Mat a) :
    (cross N N X).trace = (Nᴴ*N*X).trace := by
  rw [cross_apply,← Matrix.trace_mul_cycle]
  simp only [Matrix.trace,Matrix.diag_apply,omitEnv_apply,Fintype.sum_prod_type]

omit [DecidableEq b] [DecidableEq e] in
theorem isometry_of_trace (N : Matrix (b × e) a ℂ)
    (ht : ∀ X, (cross N N X).trace = X.trace) : Nᴴ*N = 1 := by
  ext i j
  have hh := ht (Matrix.single j i 1)
  rw [output_trace] at hh
  simpa [Matrix.trace,Matrix.mul_apply,Matrix.one_apply,Matrix.single_apply,ite_and,eq_comm]
    using hh

#print axioms minimal_iff
#print axioms output_trace
#print axioms isometry_of_trace
end Phase.Operations
