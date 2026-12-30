import OrderOrdinary

/-!
# The unrestricted tester is normalized on every independent product
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


variable {Ω : Type} [Fintype Ω]

def NormalOnChannels (T : Mat Triple) := ∀ X Y Z : Device, Fits X → Fits Y → Fits Z →
  (T * tensor3 X Y Z).trace = 1

def FullTest (H : Ω → Mat Triple) := (∀ i, (H i).PosSemidef) ∧ NormalOnChannels (∑ i, H i)

theorem restriction {T : Mat Triple} (n : NormalOnChannels T) (x y z : ℂ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    (T * ordinary (state3 x y z)).trace = 1 := by
  rw [← product_choi]
  exact n _ _ _ (physical_qubit hx) (physical_qubit hy) (physical_qubit hz)

theorem full_domain {H : Ω → Mat Triple} (t : FullTest H) :
    Realizes (fun i => cut (H i)) jointRaw := compressed_three _ t.1 (restriction t.2)

def appendPorts (i : DoublePin) (a b : Bit) : Triple := (place a i.1, place b i.2)

def joinPins : (DoublePin × Bit × Bit) ≃ Triple where
  toFun i := appendPorts i.1 i.2.1 i.2.2
  invFun j := ((pairBits j.1,pairBits j.2),low j.1,low j.2)
  left_inv := by
    rintro ⟨⟨i,j⟩,a,b⟩
    simp [appendPorts,(unpack _ _).1,(unpack _ _).2]
  right_inv := by rintro ⟨i,j⟩; simp [appendPorts,pack]

theorem expandPins (f : Triple → ℂ) :
    (∑ i, f i) = ∑ u : DoublePin, ∑ b, ∑ a, f (appendPorts u a b) := by
  rw [← joinPins.sum_comp f, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ => by rw [Fintype.sum_prod_type,Finset.sum_comm]; rfl

theorem triple_components (X Y Z : Device) (i j : DoublePin) (a b c d : Bit) :
    tensor3 X Y Z (appendPorts i a b) (appendPorts j c d) =
      tensor2 X Y i j * Z (a,b) (c,d) := by
  simp only [appendPorts, tensor2, tensor3, Matrix.of_apply,ports,(leading _ _).1,(leading _ _).2,
    (unpack _ _).1,topBit,botBit]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.restriction
#print axioms Phase.ThreeCalls.full_domain
#print axioms Phase.ThreeCalls.expandPins
#print axioms Phase.ThreeCalls.triple_components

