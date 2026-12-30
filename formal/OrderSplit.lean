import OrderPOVM

/-!
# Separate the final input bit and the two inputs queried first
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

abbrev PairIx := Fin 4
abbrev Bit := Fin 2
abbrev Lab := Bit × PairIx

def pairBits : Ix → PairIx := ![0,0,1,1,2,2,3,3]
def place (z : Bit) : PairIx → Ix := ![![0,2,4,6], ![1,3,5,7]] z

theorem pack (i : Ix) : place (low i) (pairBits i) = i := by
  fin_cases i <;> rfl

theorem unpack (z : Bit) (i : PairIx) : low (place z i) = z ∧ pairBits (place z i) = i := by
  fin_cases z <;> fin_cases i <;> decide +kernel

def halves : Lab ≃ Ix where
  toFun i := place i.1 i.2
  invFun j := (low j,pairBits j)
  left_inv := fun i => Prod.ext (unpack i.1 i.2).1 (unpack i.1 i.2).2
  right_inv := pack

def layer (F : CM) (z : Bit) : Mat PairIx := F.submatrix (place z) (place z)
def layers (F : CM) := ∑ z, layer F z

theorem trace_layers (F : CM) : (layers F).trace = F.trace := by
  rw [layers,Matrix.trace_sum]
  have h := halves.sum_comp fun i => F i i
  rw [Fintype.sum_prod_type] at h
  exact h

theorem last_form (a b c : ℝ) (t : ℂ) : Last (shape false a b c t) := by
  rw [← plate_last]
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [plate,low] at *

theorem layer_form (a b c : ℝ) (t : ℂ) :
    layers (shape false a b c t) =
      diagonal ![(a:ℂ)+b,(c:ℂ)+c,(c:ℂ)+c,(a:ℂ)+b] := by
  rw [← plate_last, layers, Fin.sum_univ_two]
  ext i j
  simp only [Matrix.add_apply,layer,Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [place,plate,add_comm]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.pack
#print axioms Phase.ThreeCalls.unpack
#print axioms Phase.ThreeCalls.trace_layers
#print axioms Phase.ThreeCalls.last_form
#print axioms Phase.ThreeCalls.layer_form

