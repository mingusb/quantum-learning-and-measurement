import StopBridgeSend
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
variable {J K : Mat (D × D)} {ρ σ : Mat (D × E)}

omit [DecidableEq D] in
theorem kraus_psd (hj : J.PosSemidef) : ∃ V : D × D → Mat D, ∑ i, choiOp (V i) = J := by
  classical
  obtain ⟨A,rfl⟩ := constant_square hj
  refine ⟨fun i => Matrix.of fun j k => A (j,k) i,?_⟩
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [Matrix.sum_apply,Matrix.mul_apply,choiOp,choiKet,vecMulVec_apply]

omit [DecidableEq D] in
theorem send_psd (hj : J.PosSemidef) (hp : ρ.PosSemidef) : (send J ρ).PosSemidef := by
  obtain ⟨V,rfl⟩ := kraus_psd hj
  rw [send_sum]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  rw [send_choi]
  exact hp.mul_mul_conjTranspose_same _

omit [DecidableEq D] in
theorem send_le (hj : J ≤ K) (hp : ρ.PosSemidef) : send J ρ ≤ send K ρ := by
  rw [Matrix.le_iff,← send_sub]
  exact send_psd (Matrix.le_iff.mp hj) hp

omit [DecidableEq D] in
theorem send_mono (hj : J.PosSemidef) (hp : ρ ≤ σ) : send J ρ ≤ send J σ := by
  rw [Matrix.le_iff,← send_difference]
  exact send_psd hj (Matrix.le_iff.mp hp)

def push (A : Matrix C B ℂ) (ρ : Mat B) := A * ρ * Aᴴ

omit [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem push_psd (A : Matrix C B ℂ) {P : Mat B} (hp : P.PosSemidef) :
    (push A P).PosSemidef := hp.mul_mul_conjTranspose_same _

omit [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem push_mono (A : Matrix C B ℂ) {P Q : Mat B} (h : P ≤ Q) :
    push A P ≤ push A Q := by
  rw [Matrix.le_iff,push,push,← Matrix.sub_mul,← Matrix.mul_sub]
  exact push_psd A (Matrix.le_iff.mp h)

omit [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem push_pure (A : Matrix C B ℂ) (a : Col B) :
    push A (project a) = project (A*a) := by
  rw [push,project,project,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq C] in
theorem push_trace {A : Matrix C B ℂ} (ha : Aᴴ * A = 1) (P : Mat B) :
    (push A P).trace = P.trace := by
  rw [push,trace_mul_comm,← Matrix.mul_assoc,ha,Matrix.one_mul]

#print axioms send_psd
#print axioms send_le
#print axioms send_mono
#print axioms push_pure
#print axioms push_trace
end Cuts
end Phase.Certification.Integrated
