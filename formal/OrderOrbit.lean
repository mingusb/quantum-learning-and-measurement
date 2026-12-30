import OrderSuffices

/-!
# A coherently permuted final input fills the whole joint cone
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 520000

def rotate (F : CM) : CM := F.submatrix turn turn
def exchange (F : CM) : CM := F.submatrix firstTwo firstTwo
def reflect (F : CM) : CM := Fᵀ.submatrix flipBits flipBits
def orbit (F : CM) := (1/3 : ℂ) • (F + rotate F + rotate (rotate F))

theorem rotate_plate (a b c d : ℝ) (x y z : ℂ) :
    rotate (plate a b c d x y z) = plate a c d b y z x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate,turn,plate]

theorem average_last (a b c : ℝ) (t : ℂ) :
    orbit (shape false a b c t) = shape true a ((b+2*c)/3) ((b+2*c)/3) (2*t/3) := by
  rw [← plate_last, ← plate_full,orbit,rotate_plate,rotate_plate]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [plate,map_ofNat] <;> ring

theorem from_fixed {F : CM} (h : F ∈ jointSet) :
    ∃ K ∈ fixSet, K.PosSemidef ∧ F = orbit K := by
  obtain ⟨a,b,t,q,e⟩ := h
  obtain ⟨d,c,hs,hb⟩ := recover_slices q
  have hn : ‖3*t/2‖ = 3*‖t‖/2 := by simp
  rw [← hn] at hs
  refine ⟨shape false a d c (3*t/2),⟨a,d,c,_,hs,rfl⟩,slice_complex hs,?_⟩
  rw [e, average_last, hb, show 3*b/3=b by ring, show 2*(3*t/2)/3=t by ring]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.rotate_plate
#print axioms Phase.ThreeCalls.average_last
#print axioms Phase.ThreeCalls.from_fixed

