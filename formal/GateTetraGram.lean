import GateTetraPair

/-!
# Orthogonal output vectors from the four tensor squares
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def product (U V : Mat D) (i : Space) : ℂ := choiKet U i.1 * choiKet V i.2
def S : Matrix Space Label ℂ := Matrix.of fun i g => product (gate g) (gate g) i

lemma product_outer (U V X Y : Mat D) :
    vecMulVec (product X Y) (star (product U V)) =
      vecMulVec (choiKet X) (star (choiKet U)) ⊗ₖ vecMulVec (choiKet Y) (star (choiKet V)) := by
  ext i j
  simp only [product,vecMulVec_apply,Pi.star_apply,star_mul,kroneckerMap_apply]
  ring

lemma S_apply (i : Space) (g : Label) : S i g = (ket g i:ℂ) / 489^2 := by
  simp only [ket,S,product,of_apply,choiKet,gate,Int.cast_mul]
  ring

theorem gram : Sᴴ * W * S = 1 := by
  ext g k
  rw [Matrix.mul_assoc]
  have hh : (Sᴴ * (W * S)) g k = (pair g k : ℂ) / ((Z:ℂ) * 489^4) := by
    simp only [Matrix.mul_apply,conjTranspose_apply,S_apply,Complex.star_def,
      map_div₀,map_pow,map_ofNat,map_intCast,W,of_apply,pair,Int.cast_sum,Int.cast_mul]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hh,pair_exact,Matrix.one_apply]
  split <;> norm_num [Z]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.product_outer
#print axioms QuantumLearning.GateTetra.S_apply
#print axioms QuantumLearning.GateTetra.gram

