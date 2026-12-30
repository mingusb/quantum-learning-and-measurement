import StopBridgeOrthogonal
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem kick_column (x : Probe p W) (v : Space p) (hv : ‖v‖ = 1) :
    ‖columns (fun i => kick i x) v‖ ≤ ‖x‖ := by
  let u := columns (fun i => kick i x) v
  have he : ⟪u,u⟫_ℂ = ∑ i, v i * ⟪u,kick i x⟫_ℂ := by
    conv_lhs => rhs; unfold u; rw [columns_apply]
    simp only [inner_sum,inner_smul_right]
  have hh : ‖u‖^2 ≤ ∑ i, ‖v i‖ * ‖⟪u,kick i x⟫_ℂ‖ := by
    have hr := norm_sum_le univ (fun i => v i * ⟪u,kick i x⟫_ℂ)
    simp only [norm_mul] at hr
    rw [← he] at hr
    simpa using hr
  have hu : (∑ i, ‖v i‖^2) = 1 := by rw [← EuclideanSpace.norm_sq_eq,hv,one_pow]
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖v i‖)
    (fun i => ‖⟪u,kick i x⟫_ℂ‖)
  rw [hu,one_mul] at hs
  have hb := ((pow_le_pow_left₀ (sq_nonneg _) hh 2).trans hs).trans (kick_row u x)
  by_cases h : u = 0
  · change ‖u‖ ≤ _
    rw [h,norm_zero]
    exact norm_nonneg _
  rw [sq (‖u‖^2)] at hb
  exact le_of_sq_le_sq ((mul_le_mul_iff_right₀
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))).mp hb) (norm_nonneg _)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def incoming (V : E →ₗᵢ[ℂ] Probe p W) (x : E) (y : Fin p → E) (i : Fin p) :=
  V (clean x (y i)) + kick i (V x)

theorem incoming_columns (V : E →ₗᵢ[ℂ] Probe p W) (x : E) (y : Fin p → E) (v : Space p) :
    columns (incoming V x y) v = V (retained x y v) + columns (fun i => kick i (V x)) v := by
  unfold incoming
  rw [columns_add]
  simp only [retained,columns_apply,map_sum,map_smul]

theorem incoming_value [FiniteDimensional ℂ E] (V : E →ₗᵢ[ℂ] Probe p W)
    (x : E) (y : Fin p → E) (i : Fin p) :
    ‖columns (incoming V x y) (frame (retained x y) i)‖^2 ≤
      (‖x‖ + root (spectrum (retained x y)) i)^2 := by
  rw [incoming_columns]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [V.norm_map,root,← frame_value,Real.sqrt_sq (norm_nonneg _),add_comm ‖x‖]
  exact add_le_add_right ((kick_column (V x) _ ((frame _).norm_eq_one i)).trans_eq
    (V.norm_map x)) _

#print axioms kick_column
#print axioms incoming_value
end Phase.MemorySchedule
