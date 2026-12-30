import StreamSignal
import StreamTestGrid

/-!
# The dimension-free one-eighth comparison for any finite list of devices
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

open Phase.Metrology


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
variable {X Y Z D U W : ∀ i, Mat (n i)}

variable [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)] {V : Spaces n}

theorem cross_eighth (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    ∃ Z : ∀ i, Mat (n i), (∀ i, cross (V i) (Z i)) ∧
      tAll V X Y / 8 ≤ ‖(∏ i, (Y i * Z i).trace) - ∏ i, (X i * Z i).trace‖ / 2 := by
  obtain ⟨k,W,hk,hk',hw,h,ht⟩ := grid_bound hv hx hy
  exact signal_eighth hv hx hy hk hk' hw h ht

def phaseBit (u : ℂ) (X Z : ∀ i, Mat (n i)) :=
  (1 + (u * ∏ i, (X i * Z i).trace).re)/2

theorem bit_eighth (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    ∃ (Z : ∀ i, Mat (n i)) (u : ℂ), (∀ i, cross (V i) (Z i)) ∧ u * conj u = 1 ∧
      tAll V X Y / 8 ≤ |phaseBit u Y Z - phaseBit u X Z| := by
  obtain ⟨Z,hz,hgap⟩ := cross_eighth hv hx hy
  obtain ⟨u,hu,he⟩ := Phase.align ((∏ i, (Y i * Z i).trace) - ∏ i, (X i * Z i).trace)
  refine ⟨Z,u,hz,hu,?_⟩
  unfold phaseBit
  rw [← sub_div,add_sub_add_left_eq_sub,← Complex.sub_re,← mul_sub,he,Complex.ofReal_re,
    abs_of_nonneg (by positivity)]
  exact hgap

end Phase.Stream

#print axioms Phase.Stream.cross_eighth
#print axioms Phase.Stream.bit_eighth

