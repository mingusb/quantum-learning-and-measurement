import OrderTraceOut

/-!
# Normalization for arbitrary, independently chosen input channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


open QuantumLearning.CombFactor

theorem first_trace {G : Mat DoublePin} (h : TP G) (v : PairIx → ℂ) :
    (∑ i : DoublePin, ∑ j : DoublePin,
      ((if i.1 = j.1 then 1 else 0) * (conj (v i.2) * v j.2)) * G j i) =
      ∑ i, conj (v i)*v i := by
  simp only [Fintype.sum_prod_type,ite_mul,zero_mul,one_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  unfold TP at h
  simp only [← Finset.mul_sum,h,mul_ite,mul_zero,mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem whole_normal (v : PairIx → ℂ) {U : Matrix Lab PairIx ℂ} (h : Isometric U)
    {X Y Z : Device} (hx : TP X) (hy : TP Y) (hz : TP Z) :
    ((whole v U)ᴴ * whole v U * tensor3 X Y Z).trace = ∑ i, conj (v i)*v i := by
  rw [← first_trace (tp_compose hx hy), Matrix.trace, expandPins]
  refine Finset.sum_congr rfl fun i _ => ?_
  have m (A : Mat Triple) (j k : Triple) : (A * tensor3 X Y Z) j k =
      ∑ l, A j l * tensor3 X Y Z l k := Matrix.mul_apply
  simp only [Matrix.diag_apply,m,expandPins,whole_gram,triple_components]
  have e (f : Bit → Bit → DoublePin → ℂ) :
      (∑ b, ∑ a, ∑ j, f b a j) = ∑ j, ∑ b, ∑ a, f b a j := by
    simp_rw [Finset.sum_comm (s:=Finset.univ (α:=Bit)) (t:=Finset.univ (α:=DoublePin))]
  rw [e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [last_trace hz (beforeTrace v U i j) (tensor2 X Y j i),erase_iso v h]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.first_trace
#print axioms Phase.ThreeCalls.whole_normal

