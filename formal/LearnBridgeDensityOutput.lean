import LearnBridgeDensityAdvantage

/-!
# Half trace distance is the optimum over all accessible effects
-/

open MeasureTheory Finset
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Density
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower
open Probe (Op expect)
open Readout (sendL send_one send_adjoint effect reduced)
open Setting (send)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    (v : Joint E H) (w : Joint F H)

def half := traceNorm (density v - density w) / 2

theorem difference : IsSelfAdjoint (density v - density w) :=
  (hermitian v).isSelfAdjoint.sub (hermitian w).isSelfAdjoint

theorem difference_trace : (density v - density w).trace.re = ‖v‖^2 - ‖w‖^2 := by
  rw [Matrix.trace_sub,trace,trace,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]

theorem gap_le {A : Op H} (ha : A.IsPositive) (hu : ‖A‖ ≤ 1) :
    reduced v A - reduced w A ≤ half v w + (‖v‖^2 - ‖w‖^2) / 2 := by
  have ha' := map_nonneg (chart H).symm ha.nonneg
  have hu' : (chart H).symm A ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ ha',StarAlgEquiv.norm_map]
    exact hu
  have h := advantage_le (difference v w) ha' hu'
  rwa [pair_sub,pair_reduced,pair_reduced,StarAlgEquiv.apply_symm_apply,advantage,
    difference_trace,add_div] at h

theorem gap_attained :
    ∃ A : Op H, IsStarProjection A ∧
      reduced v A - reduced w A = half v w + (‖v‖^2 - ‖w‖^2) / 2 := by
  obtain ⟨A,ha,h⟩ := advantage_attained (difference v w)
  refine ⟨chart H A,ha.map _,?_⟩
  rwa [pair_sub,pair_reduced,pair_reduced,advantage,difference_trace,add_div] at h

theorem half_nonneg : 0 ≤ half v w :=
  div_nonneg (traceNorm_nonneg _) (by norm_num)

theorem half_bound (he : ‖v‖ = ‖w‖) {A : Op H} (ha : A.IsPositive) (hu : ‖A‖ ≤ 1) :
    |reduced v A - reduced w A| ≤ half v w := by
  have hp := sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg A ha.nonneg).mp hu)
  have hk : ‖1-A‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mpr (sub_le_self _ ha.nonneg)
  have h := gap_le v w ha hu
  have k := gap_le v w (ContinuousLinearMap.nonneg_iff_isPositive.mp hp) hk
  rw [map_sub,map_sub,Readout.reduced_one,Readout.reduced_one] at k
  rw [abs_le]
  constructor <;> rw [he] at h k <;> linarith only [h,k]

theorem half_attained (he : ‖v‖ = ‖w‖) :
    ∃ A : Op H, IsStarProjection A ∧ |reduced v A - reduced w A| = half v w := by
  obtain ⟨A,ha,h⟩ := gap_attained v w
  rw [he,sub_self,zero_div,add_zero] at h
  exact ⟨A,ha,by rw [h,abs_of_nonneg (half_nonneg _ _)]⟩

#print axioms gap_attained
#print axioms half_bound
#print axioms half_attained

end Density
end QuantumLearning.Control
