import StopBridgeEquipartition

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}

def pop (w : n → ℝ) : Mat n := diagonal fun x => (w x : ℂ)

def purify (w : n → ℝ) : Mat n := pop fun x => Real.sqrt (w x)

theorem purify_eq {w : n → ℝ} (hw : ∀ x, 0 ≤ w x) :
    purify w * (purify w)ᴴ = pop w := by
  rw [purify,pop,pop,diagonal_conjTranspose,diagonal_mul_diagonal,
    diagonal_eq_diagonal_iff]
  intro x
  simp [← Complex.ofReal_mul,Real.mul_self_sqrt (hw x)]

theorem pop_trace (w : n → ℝ) : (pop w).trace = ((∑ x, w x : ℝ) : ℂ) := by
  simp [pop]

theorem pop_mul (w z : n → ℝ) : pop w * pop z = pop (fun x => w x * z x) := by
  simp [pop,diagonal_mul_diagonal]

omit [Fintype n] in
theorem pop_hermitian (w : n → ℝ) : (pop w).IsHermitian := by
  show (pop w)ᴴ = _
  rw [pop,diagonal_conjTranspose,diagonal_eq_diagonal_iff]
  intro x
  simp

variable (G : Groups n (Option ι)) (S : Simplex ι)

def diagFamily (G : Groups n (Option ι)) (S : Simplex ι) (i : ι) : Mat n :=
  pop fun x => S.z (G.eqv x).1 i

omit [DecidableEq ι] in
theorem Groups.state (G : Groups n (Option ι)) :
    (pop G.w).trace = 1 ∧ (pop G.w).PosDef ∧ purify G.w * (purify G.w)ᴴ = pop G.w := by
  have hp (x : n) : 0 < G.w x := by
    have : Nonempty n := ⟨x⟩
    exact lt_of_lt_of_le (by positivity) (G.bounds x).1
  refine ⟨?_,Matrix.PosDef.diagonal (fun x => ?_),purify_eq (fun x => (hp x).le)⟩
  · have h := G.integral (fun _ => 1)
    have hn : (Fintype.card (Option ι) : ℝ) ≠ 0 := by positivity
    simp only [mul_one,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel₀ hn] at h
    rw [pop_trace,h,Complex.ofReal_one]
  rw [Complex.pos_iff]
  simp [hp x]

theorem diag_balance :
    ∑ i, diagFamily G S i * diagFamily G S i = (Fintype.card ι : ℂ) • (1 : Mat n) := by
  ext x y
  by_cases h : x = y
  · subst y
    simpa [diagFamily,pop,Matrix.sum_apply] using congrArg Complex.ofReal (S.length (G.eqv x).1)
  simp [diagFamily,pop,Matrix.sum_apply,h]

theorem diag_center (i : ι) : (pop G.w * diagFamily G S i).trace = 0 := by
  have h := G.integral (fun g => S.z g i)
  rw [S.mean,mul_zero] at h
  rw [diagFamily,pop_mul,pop_trace,h,Complex.ofReal_zero]

theorem diag_gram : gram (pop G.w) (diagFamily G S) = 1 := by
  ext i j
  have h := G.integral (fun g => S.z g i * S.z g j)
  have hn : (Fintype.card (Option ι) : ℝ) ≠ 0 := by positivity
  rw [S.second,← mul_assoc,inv_mul_cancel₀ hn,one_mul] at h
  simp only [gram,of_apply,diagFamily,pop_mul,pop_trace,h]
  simp [Matrix.one_apply,apply_ite Complex.ofReal]

#print axioms Groups.state
#print axioms diag_balance
#print axioms diag_center
#print axioms diag_gram
end Phase.EchoMemory.Probes
