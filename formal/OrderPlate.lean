import OrderMasks

/-!
# Matrix coordinates before averaging over identical slots
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

def flipBits : Ix → Ix := ![7,6,5,4,3,2,1,0]
def turn : Ix → Ix := ![0,2,4,6,1,3,5,7]
def firstTwo : Ix → Ix := ![0,1,4,5,2,3,6,7]

def Reflects (F : CM) := ∀ i j, F i j = F (flipBits j) (flipBits i)
def Cyclic (F : CM) := ∀ i j, F i j = F (turn i) (turn j)
def Exchanged (F : CM) := ∀ i j, F i j = F (firstTwo i) (firstTwo j)
def Last (F : CM) := ∀ i j, low i ≠ low j → F i j = 0
def Diag (F : CM) := ∀ i j, i ≠ j → F i j = 0

def plate (a b c d : ℝ) (x y z : ℂ) : CM :=
  !![a, conj x, conj y, 0, conj z, 0, 0, 0;
     x, b, 0, -conj y, 0, -conj z, 0, 0;
     y, 0, c, -conj x, 0, 0, -conj z, 0;
     0, -y, -x, d, 0, 0, 0, conj z;
     z, 0, 0, 0, d, -conj x, -conj y, 0;
     0, -z, 0, 0, -x, c, 0, conj y;
     0, 0, -z, 0, -y, 0, b, conj x;
     0, 0, 0, z, 0, y, x, a]

theorem plate_full (a b : ℝ) (t : ℂ) : plate a b b b t t t = shape true a b b t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plate,shape,ends,lone,rest,edges,lower3,toC_apply]

theorem plate_last (a b c : ℝ) (t : ℂ) : plate a b c c 0 t t = shape false a b c t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plate,shape,ends,lone,rest,edges,lower2,toC_apply]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.plate_full
#print axioms Phase.ThreeCalls.plate_last

