import OrderPairState

/-!
# Every constructed total is normalized on independently assigned channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {n : Type} [Fintype n] [DecidableEq n] {F : CM}

theorem prepared_test {v : n → ℂ} (hv : Prepared v) (M : Mat n)
    (hM : ∀ i, M i i = 1) :
    ((diagonal v)ᴴ * diagonal v * M).trace = 1 := by
  rw [diagonal_conjTranspose,diagonal_mul_diagonal,Matrix.trace]
  simp only [Matrix.diag_apply,diagonal_mul,hM, mul_one]
  exact hv

theorem norm_parallel {B : CM} (p : Parallel B) :
    Normal (Bᴴ * B) ∧ Diag (Bᴴ * B) := by
  obtain ⟨v,hv,rfl⟩ := p
  refine ⟨(normal_iff _).2 (fun x y z _ _ _ => prepared_test hv _ (state_diag x y z)),?_⟩
  rw [diagonal_conjTranspose,diagonal_mul_diagonal]
  exact fun i j h => diagonal_apply_ne _ h

theorem norm_last {B : Matrix Lab Ix ℂ} (p : HasLast B) :
    Normal (Bᴴ * B) ∧ Last (Bᴴ * B) := by
  obtain ⟨v,U,hv,hu,rfl⟩ := p
  refine ⟨(normal_iff _).2 ?_,routed_final _⟩
  intro x y z _ _ _
  rw [eval_layers (F:=(lastRows v U)ᴴ * lastRows v U) (routed_final _),rows_layers hu]
  exact prepared_test hv _ (pair_diag x y)

theorem normal_orbit (h : Normal F) : Normal (orbit F) := by
  rw [normal_iff] at h ⊢
  intro x y z hx hy hz
  have he (A B C : CM) :
      eval3 ((1/3:ℂ) • (A+B+C)) x y z =
        (1/3) * (eval3 A x y z + eval3 B x y z + eval3 C x y z) := by
    simp only [eval3,Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,smul_eq_mul]
  rw [orbit,he,eval_turn,eval_turn,eval_turn,h _ _ _ hx hy hz,h _ _ _ hy hz hx,
    h _ _ _ hz hx hy]
  norm_num

theorem norm_choice {B : Matrix (Fin 3 × Lab) Ix ℂ} (p : HasChoice B) :
    Normal (Bᴴ * B) := by
  obtain ⟨L,hL,rfl⟩ := p
  rw [superpose_gram]
  exact normal_orbit (norm_last hL).1

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.prepared_test
#print axioms Phase.ThreeCalls.norm_parallel
#print axioms Phase.ThreeCalls.norm_last
#print axioms Phase.ThreeCalls.normal_orbit
#print axioms Phase.ThreeCalls.norm_choice

