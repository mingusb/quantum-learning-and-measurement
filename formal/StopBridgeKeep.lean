import StopBridgeControlled
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

open QuantumLearning.CombFactor

variable {r t s m : ℕ} {H B R : Type} [Fintype H] [Fintype B] [Fintype R]
  {ks : List ℕ} {K : MatrixPath p r} {D : Matrix (Fin p) (Fin r) ℝ}
  {X : H → Params r → Direction t → ℂ}
variable {n q : Type} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
  {W : Matrix (n × q) (Direction p) ℂ}
  {f : Params r → Mat n} {A : Option (Fin r) → Mat n}

def Keeps (f : Params r → Mat n) (m : ℕ) (X : H → Params r → Direction t → ℂ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (success : R)
      (M : H × R → Matrix (Direction t) (Slots m n) ℂ),
    NormalFamily M ∧ ∀ θ a, M (a,success) *ᵥ productKet m (f θ) = X a θ

theorem Keeps.start (f : Params r → Mat n) {u : H → ℝ} (hn : ∑ a, u a^2 = 1) :
    Keeps (t:=0) f 0 (fun a _ i => ((u a • basis none) i : ℝ)) := by
  refine ⟨Unit,inferInstance,(),fun w => (u w.1 : ℂ) • emptyWire n 0,?_,?_⟩
  · intro C hc
    have h := empty_normal n 0 C hc
    simp only [Fintype.sum_unique] at h
    simp only [Fintype.sum_prod_type,Fintype.sum_unique,conjTranspose_smul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.trace_smul,h,smul_eq_mul,← starRingEnd_apply,Complex.conj_ofReal,mul_one,
      ← pow_two,← Complex.ofReal_pow,← Complex.ofReal_sum,hn,Complex.ofReal_one]
  intro θ a
  rw [Matrix.smul_mulVec, empty_state]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]

theorem real_complete {E F : Type} [Fintype F] [DecidableEq E]
    {P : B → Matrix F E ℝ} (hc : ∑ j, (P j)ᵀ * P j = 1) :
    ∑ j, ((P j).map Complex.ofReal)ᴴ * (P j).map Complex.ofReal = 1 := by
  ext i j
  have hi := congrArg Complex.ofReal (Matrix.ext_iff.mpr hc i j)
  simpa [Matrix.sum_apply,Matrix.mul_apply,Complex.ofReal_sum,Matrix.one_apply,
    apply_ite Complex.ofReal] using hi

def mergeHistory (H R F B : Type) : Branch H B × (R × F) ≃ ((H × R) × F) × B where
  toFun w := (((w.1.1,w.2.1),w.2.2),w.1.2)
  invFun w := (⟨w.1.1.1,w.2⟩,w.1.1.2,w.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem normal_reindex {E : Type} [Fintype E]
    {M : R → Matrix E (Slots m n) ℂ} (hn : NormalFamily M) (e : H ≃ R) :
    NormalFamily (fun h => M (e h)) := by
  intro C hc
  exact (e.sum_comp (fun a => ((M a)ᴴ * M a * tensor C).trace)).trans (hn C hc)

#print axioms Keeps.start
#print axioms real_complete
#print axioms normal_reindex
end Phase.MemorySchedule
