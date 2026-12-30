import StopBridgeTailMinimum
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def columns (y : Fin p → E) : Space p →ₗ[ℂ] E where
  toFun v := ∑ i, v i • y i
  map_add' _ _ := by simp [add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul,Finset.smul_sum]

theorem columns_apply (y : Fin p → E) (v : Space p) :
    columns y v = ∑ i, v i • y i := rfl

theorem columns_map (y : Fin p → E) (v : Space p) (A : E →ₗ[ℂ] F) :
    columns (fun i => A (y i)) v = A (columns y v) := by
  simp only [columns_apply,map_sum,map_smul]

theorem columns_add (y z : Fin p → E) (v : Space p) :
    columns (fun i => y i + z i) v = columns y v + columns z v := by
  simp only [columns_apply,smul_add,sum_add_distrib]

theorem columns_basis (y : Fin p → E) (j : Fin p) :
    columns y (EuclideanSpace.basisFun (Fin p) ℂ j) = y j := by
  simp [columns_apply,EuclideanSpace.basisFun_apply,PiLp.single_apply,ite_smul]

theorem frame_rows (b : Frame p) (j k : Fin p) :
    ∑ i, b i k * conj (b i j) = if j = k then 1 else 0 := by
  have h := b.sum_inner_mul_inner (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)
  simpa only [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,map_one,one_mul,
    PiLp.single_apply,apply_ite conj,map_zero,mul_comm,eq_comm (a:=k) (b:=j)] using h

theorem columns_total (b : Frame p) (y : Fin p → E) :
    ∑ i, ‖columns y (b i)‖^2 = ∑ i, ‖y i‖^2 := by
  apply Complex.ofReal_injective
  have hn (v : E) : ((‖v‖^2 : ℝ) : ℂ) = ⟪v,v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow]
  simp only [Complex.ofReal_sum,hn,columns_apply,sum_inner]
  simp only [inner_sum]
  simp only [inner_smul_left,inner_smul_right,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_mul,frame_rows,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem columns_spectrum [FiniteDimensional ℂ E] (y : Fin p → E) :
    ∑ i, spectrum (columns y) i = ∑ i, ‖y i‖^2 := by
  rw [← frame_total _ (EuclideanSpace.basisFun _ _),columns_total]

#print axioms columns_total
#print axioms columns_spectrum
end Phase.MemorySchedule
