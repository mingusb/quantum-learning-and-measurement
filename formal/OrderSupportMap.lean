import OrderSingle
import OrderComparison

/-!
# Compression to the diagonal Choi support preserves every probability
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω]

def copyBasis (n : Type) [DecidableEq n] : Matrix (n × n) n ℂ :=
  Matrix.of fun i j => if i = (j,j) then 1 else 0

def ordinary (R : Mat n) : Mat (n × n) := copyBasis n * R * (copyBasis n)ᴴ
def cut (H : Mat (n × n)) : Mat n := (copyBasis n)ᴴ * H * copyBasis n

theorem basis_choi (R : Mat n) (i j k l : n) :
    ordinary R (i,k) (j,l) = if i=k ∧ j=l then R i j else 0 := by
  simp only [ordinary,sandwich_sum,copyBasis,Matrix.of_apply,Prod.mk.injEq]
  by_cases a : i = k <;> by_cases b : j = l
  · subst k; subst l
    simp [ite_mul,apply_ite (⇑(starRingEnd ℂ)),mul_ite]
  · have h (x : n) : ¬(j=x ∧ l=x) := fun e => b (e.1.trans e.2.symm)
    simp [h,b]
  · have h (x : n) : ¬(i=x ∧ k=x) := fun e => a (e.1.trans e.2.symm)
    simp [h,a]
  · have h (x : n) : ¬(i=x ∧ k=x) := fun e => a (e.1.trans e.2.symm)
    simp [h,a]

theorem basis_action (R X : Mat n) (i j : n) :
    ∑ k, ∑ l, ordinary R (k,i) (l,j) * X k l = R i j * X i j := by
  simp [basis_choi,ite_mul,ite_and]

theorem cut_sum (H : Ω → Mat (n × n)) : ∑ y, cut (H y) = cut (∑ y, H y) := by
  simp only [cut,Matrix.mul_sum,Matrix.sum_mul]

theorem cut_psd {H : Mat (n × n)} (h : H.PosSemidef) : (cut H).PosSemidef :=
  h.conjTranspose_mul_mul_same _

theorem cut_law (H : Mat (n × n)) (R : Mat n) :
    (H * ordinary R).trace = (cut H * R).trace := effect_output _ _ _

theorem compressed_three (H : Ω → Mat (Ix × Ix)) (h : ∀ i, (H i).PosSemidef)
    (n : ∀ x y z : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
      ((∑ i, H i)*ordinary (state3 x y z)).trace = 1) :
    Realizes (fun i => cut (H i)) jointRaw := by
  refine ⟨fun i => cut_psd (h i), (normal_iff _).2 ?_⟩
  intro x y z hx hy hz
  rw [eval3,cut_sum,← cut_law,n x y z hx hy hz]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.basis_choi
#print axioms Phase.ThreeCalls.basis_action
#print axioms Phase.ThreeCalls.cut_sum
#print axioms Phase.ThreeCalls.cut_psd
#print axioms Phase.ThreeCalls.cut_law
#print axioms Phase.ThreeCalls.compressed_three

