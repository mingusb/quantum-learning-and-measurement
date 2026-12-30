import OrderPrepare

/-!
# An isometric superposition of the three placements of the final call
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

def cols (B : Matrix Lab Ix ℂ) := B.submatrix id turn
def branch (B : Matrix Lab Ix ℂ) : Fin 3 → Matrix Lab Ix ℂ := ![B, cols B, cols (cols B)]
def third : ℂ := (Real.sqrt (1/3) : ℂ)
def superpose (B : Matrix Lab Ix ℂ) := third • listMatrix (branch B)

def HasChoice (D : Matrix (Fin 3 × Lab) Ix ℂ) :=
  ∃ B, HasLast B ∧ D = superpose B

theorem cols_gram (B : Matrix Lab Ix ℂ) : (cols B)ᴴ * cols B = rotate (Bᴴ * B) := by
  ext i j
  rfl

theorem third_sq : star third * third = 1/3 := by
  rw [third,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem third_normal : Prepared (fun _ : Fin 3 => third) := by
  rw [Prepared,Fin.sum_univ_three,← Complex.star_def,third_sq]
  norm_num

theorem superpose_gram (B : Matrix Lab Ix ℂ) :
    (superpose B)ᴴ * superpose B = orbit (Bᴴ * B) := by
  rw [superpose,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,third_sq,
    list_gram,Fin.sum_univ_three]
  simp only [branch, Matrix.cons_val, cols_gram,orbit]

theorem make_choice {F : CM} (h : F ∈ jointSet) :
    ∃ B, HasChoice B ∧ Bᴴ*B = F := by
  obtain ⟨K,hK,_,he⟩ := from_fixed h
  obtain ⟨B,hB,hg⟩ := make_last hK
  exact ⟨superpose B,⟨B,hB,rfl⟩,by rw [superpose_gram,hg,he]⟩

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.cols_gram
#print axioms Phase.ThreeCalls.third_sq
#print axioms Phase.ThreeCalls.third_normal
#print axioms Phase.ThreeCalls.superpose_gram
#print axioms Phase.ThreeCalls.make_choice

