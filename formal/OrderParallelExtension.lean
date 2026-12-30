import OrderEveryTester

/-!
# Parallel strategies with full Choi labels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


def noCross (T : Mat Triple) := ∀ i j : Triple, i.1 ≠ j.1 → T i j = 0
def noLast (T : Mat Triple) := ∀ i j : Triple, low i.1 ≠ low j.1 → T i j = 0

theorem cut_entry (T : Mat Triple) (i j : Ix) : cut T i j = T (i,i) (j,j) := by
  simp [cut,copyBasis,Matrix.mul_apply,ite_mul,mul_ite]

theorem tp3 {X Y Z : Device} (hx : TP X) (hy : TP Y) (hz : TP Z) :
    TP (tensor3 X Y Z) := by
  intro i j
  have frontsum (f : Ix → ℂ) : ∑ u, f u = ∑ a, ∑ x, f (place a x) := by
    simpa only [halves,Equiv.coe_fn_mk,Fintype.sum_prod_type] using (halves.sum_comp f).symm
  obtain ⟨a,i,rfl⟩ : ∃ a i', place a i' = i := ⟨_,_,pack i⟩
  obtain ⟨b,j,rfl⟩ : ∃ b j', place b j' = j := ⟨_,_,pack j⟩
  have eq (z : Bit) (x : PairIx) :
      tensor3 X Y Z (place z x,place a i) (place z x,place b j) =
      tensor2 X Y (x,i) (x,j) * Z (z,a) (z,b) := triple_components X Y Z (x,i) (x,j) z a z b
  rw [frontsum]
  simp_rw [eq, ← Finset.sum_mul,tp_compose hx hy i j, ← Finset.mul_sum,hz a b]
  have e : place a i = place b j ↔ a = b ∧ i = j := by
    exact (halves.injective.eq_iff (a:=(a,i)) (b:=(b,j))).trans (by simp)
  simp [e,mul_ite,← ite_and]

def parallelPorts (v : Ix → ℂ) : Matrix Ix Triple ℂ :=
  Matrix.of fun i j => if i = j.1 then v j.2 else 0

theorem parallel_entry (v : Ix → ℂ) (i j : Triple) :
    ((parallelPorts v)ᴴ * parallelPorts v) i j =
      if i.1 = j.1 then conj (v i.2) * v j.2 else 0 := by
  simp [parallelPorts,Matrix.mul_apply,ite_mul,mul_ite,eq_comm]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.cut_entry
#print axioms Phase.ThreeCalls.tp3
#print axioms Phase.ThreeCalls.parallel_entry

