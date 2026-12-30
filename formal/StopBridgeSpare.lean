import StopBridgeDriven

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

def attach (o : D) : Matrix (D × B) B ℂ :=
  Matrix.of fun w i => (1 : Mat D) w.1 o * (1 : Mat B) w.2 i

def flip (D B : Type) [DecidableEq D] [DecidableEq B] : Matrix (B × D) (D × B) ℂ :=
  (1 : Mat (D × B)).submatrix Prod.swap id

def padded (o : D) (W : Mat D) (F : Matrix B A ℂ) : Matrix (B × D) A ℂ :=
  Matrix.of fun w i => W w.2 o * F w.1 i

lemma attach_gram (o : D) : (attach (B:=B) o)ᴴ * attach (B:=B) o = 1 := by
  ext i j
  simp [attach,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,eq_comm]

lemma flip_gram : (flip D B)ᴴ * flip D B = 1 := by
  unfold flip
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  exact (Matrix.submatrix_mul_equiv 1 1 id (Equiv.prodComm B D) id).trans
    (by rw [Matrix.one_mul,Matrix.submatrix_id_id])

omit [DecidableEq A] [Fintype A] in
lemma spare_wire (o : D) (W : Mat D) (F : Matrix B A ℂ) :
    flip D B * ((W ⊗ₖ (1:Mat B)) * (attach (B:=B) o * F)) = padded o W F := by
  ext i j
  simp [flip,padded,attach,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type]

theorem Driven.spare {F : Mat D → Matrix B A ℂ} (h : Driven D A m F) (o : D) (j : ℕ) :
    Driven D A (m+j) (fun V => padded o (V^j) (F V)) := by
  have hh := ((h.change (attach_gram (B:=B) o)).feed j).change flip_gram
  simpa only [spare_wire] using hh

lemma powered_unitary {V : Mat D} (hv : Vᴴ*V=1) (j : ℕ) : (V^j)ᴴ * V^j = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ',Matrix.conjTranspose_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul,ih]

omit [DecidableEq B] [Fintype B] [DecidableEq A] [Fintype A] in
lemma padded_reduced (o : D) {W : Mat D} (hw : Wᴴ*W=1) (F : Matrix B A ℂ) :
    reduced (padded o W F) = vectorChoi F := by
  ext i j
  rw [reduced,operator_apply]
  have h := congrArg (fun M : Mat D => M o o) hw
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq] at h
  calc
    _ = (∑ e, star (W e o) * W e o) * (F i.1 i.2 * star (F j.1 j.2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp only [split,padded,Matrix.of_apply,star_mul]
      ring
    _ = _ := by rw [h,one_mul]; rfl

#print axioms Driven.spare
#print axioms padded_reduced
end Phase.Radius
