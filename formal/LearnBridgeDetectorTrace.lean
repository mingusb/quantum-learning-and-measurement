import LearnBridgeDetectorBorn

/-!
# Domination by the finite trace measure for arbitrary measurable records
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
namespace Readout
variable {Ω : Type*} [MeasurableSpace Ω] [CompleteSpace H] [CompleteSpace G]

namespace Detector
variable (D : Detector Ω H G) {s : Set Ω}

omit [CompleteSpace H] [CompleteSpace G] in
theorem opNorm_trace {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] G) :
    ‖A‖^2 ≤ ∑ i, ‖A (B i)‖^2 := by
  have hp : 0 ≤ ∑ i, ‖A (B i)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) hp).mp
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) ?_
  intro x
  have he : A x = ∑ i, inner ℂ (B i) x • A (B i) := by
    exact (congrArg A (B.sum_repr' x)).symm.trans (by simp only [map_sum,map_smul])
  refine (congrArg norm he).le.trans ((norm_sum_le _ _).trans ?_)
  simp only [norm_smul]
  have hh := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun i => ‖inner ℂ (B i) x‖) (fun i => ‖A (B i)‖)
  rw [B.sum_sq_norm_inner_right,Real.sqrt_sq (norm_nonneg _),mul_comm ‖x‖] at hh
  exact hh

variable [FiniteDimensional ℂ H]

def traceMeasure : Measure Ω :=
  Measure.sum (fun i => D.direct (stdOrthonormalBasis ℂ H i))

theorem trace_apply (hs : MeasurableSet s) :
    D.traceMeasure s =
      ENNReal.ofReal (∑ i, ‖D.branch s (stdOrthonormalBasis ℂ H i)‖^2) := by
  rw [traceMeasure,Measure.sum_apply _ hs,tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp_rw [D.direct_apply _ hs]

instance finite_trace : IsFiniteMeasure D.traceMeasure where
  measure_univ_lt_top := by
    rw [trace_apply D MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top

theorem trace_bound (S : Bath H 1) (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) :
    D.experiment S T M ≤ D.traceMeasure := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [trace_apply D hs,experiment,local_apply D _ hs]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := (send (D.branch s)).le_of_opNorm_le (send_le _) (S.full.accepted T M)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow]
  change ‖D.branch s‖^2 * S.full.born T M ≤ _
  rw [full_born S M ha hT,mul_one]
  exact opNorm_trace _ _

#print axioms opNorm_trace
#print axioms trace_bound

end Detector
end Readout
end QuantumLearning.Control
