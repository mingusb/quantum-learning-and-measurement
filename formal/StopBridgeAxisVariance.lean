import StopBridgeImaginary
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

namespace Quadratures
variable {n m : ℕ}

variable {Q : Type} [Fintype Q]

theorem separated (B : Matrix (Modes n) Q ℂ) (i : Fin n) :
    ⟪pureKet B (rise i),pureKet B (fall i)⟫_ℂ = 0 := by
  rw [pureKet_inner,Matrix.mul_assoc,rise,fall,Matrix.conjTranspose_single,
    Matrix.single_mul_single_of_ne _ _ _ _ (Option.some_ne_none i),Matrix.mul_zero,
    Matrix.trace_zero]

theorem column_short (B : Matrix (Modes n) Q ℂ) (hb : ‖pureVec B‖ = 1) (a : Axes n) :
    ‖pureKet B (A n (some a))‖^2 ≤ 1 := by
  obtain ⟨j,rfl|rfl⟩ := axes a
  · rw [first_state,norm_sub_sq (𝕜:=ℂ),separated]
    simp only [map_zero,mul_zero,sub_zero,rise,fall,transition_norm]
    rw [← normalized B hb]
    exact add_le_add_right (single_le_sum (f:=fun i => weight B (some i))
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)) _
  · rw [second_state,norm_smul,Complex.norm_I,one_mul,norm_add_sq (𝕜:=ℂ),separated]
    simp only [map_zero,mul_zero,add_zero,rise,fall,transition_norm]
    rw [← normalized B hb]
    exact add_le_add_right (single_le_sum (f:=fun i => weight B (some i))
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)) _

def coordinate (a : Axes n) : Matrix (Fin 1) (Axes n) ℝ :=
  Matrix.of fun _ b => if a = b then 1 else 0

theorem individual (hm : 0 < m) (a : Axes n) :
    JointReports m (U n) 0 (coordinate a) (indiv m • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  apply (jointReports_iff_feasible hm (sensor n)).mpr
  refine ⟨ground n * (ground n)ᴴ,?_⟩
  apply pure_feasible (A n) (ground n) (fun _ => unitReport m a) (ground_trace n)
  · intro b c
    rw [unitReport_norm]
    simp [Subsingleton.elim b c]
  · exact fun _ => unitReport_anchor m a
  · exact fun _ i => unitReport_response hm a i

theorem individual_minimum (hm : 0 < m) (a : Axes n) :
    IsLeast {v : ℝ | JointReports m (U n) 0 (coordinate a)
      (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))} (indiv m) := by
  refine ⟨individual hm a,fun v hv => ?_⟩
  obtain ⟨ρ,L,hf⟩ := (jointReports_iff_feasible hm (sensor n)).mp hv
  obtain ⟨B,z,hb,hz,hl⟩ := hf.pure_vectors
  have he := column_short B (pureVec_unit hb hf.rho_trace) a
  have hd : ‖z 0‖^2 = v := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),hz]
    simp
  have hh := (Complex.re_le_norm _).trans
    (norm_inner_le_norm (𝕜:=ℂ) (z 0) (pureKet B (A n (some a))))
  have hr := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(m:ℝ) by positivity)
  rw [hl,hf.gain,coordinate,Matrix.of_apply,ite_eq_left rfl] at hr
  have hu := pow_le_pow_left₀ zero_le_one hr 2
  simp only [one_pow,mul_pow,hd] at hu
  unfold indiv
  apply (div_le_iff₀ (by positivity : 0 < 4*(m:ℝ)^2)).mpr
  nlinarith only [hu,mul_le_mul_of_nonneg_left he (show 0 ≤ (m:ℝ)^2*v by rw [←hd]; positivity)]

#print axioms column_short
#print axioms individual
#print axioms individual_minimum
end Quadratures
end Phase.UnitaryMemory
