import LearnBridgeMeshIntegral

/-!
# The microscopic time-averaged representative
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
open Mesh Probe Volterra
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {M : Bath E a} {r : Cells n m} {x : Times n}

namespace Bath

def meanField (M : Bath E a) (T : ℝ) (i : Fin m) (j : Fin 3) :=
  (step T m)⁻¹ • (∫ t in cell T i, M.field j t)

def stepField (M : Bath E a) (T : ℝ) (m : ℕ) (j : Fin 3) (t : ℝ) :=
  ∑ i : Fin m, (cell T i).indicator (fun _ => M.meanField T i j) t

omit [CompleteSpace E] in
theorem stepField_cell (M : Bath E a) (hT : 0 < T) {i : Fin m} {t : ℝ} (ht : t ∈ cell T i)
    (j : Fin 3) : M.stepField T m j t = M.meanField T i j := by
  rw [stepField, sum_eq_single_of_mem i (mem_univ _), Set.indicator_of_mem ht]
  intro k _ hk
  exact Set.indicator_of_notMem (fun h => hk (unique_cell hT h ht)) _

omit [CompleteSpace E] in
theorem meanField_bound (M : Bath E a) (hT : 0 < T) (i : Fin m) (j : Fin 3) :
    ‖M.meanField T i j‖ ≤ a := by
  have ht := step_pos hT (Nat.zero_lt_of_lt i.isLt)
  have hi : IntegrableOn (fun _ => a) (cell T i) :=
    integrableOn_const (by rw [cell_volume]; finiteness)
  rw [meanField, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_le_iff₀ ht]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall (M.bound j))).trans_eq ?_
  rw [setIntegral_const, Measure.real, cell_volume, ENNReal.toReal_ofReal ht.le, smul_eq_mul]

theorem meanField_star (M : Bath E a) (T : ℝ) (i : Fin m) (j : Fin 3) :
    star (M.meanField T i j) = M.meanField T i j := by
  have hb : Generator (M.field j) a := ⟨M.bochner j, M.bound j⟩
  rw [meanField, star_smul, star_trivial, cell,
    star_integral (Probe.Generator.local_integrable hb _ _)]
  simp only [field_star]

theorem stepField_star (M : Bath E a) (T : ℝ) (m : ℕ) (j : Fin 3) (t : ℝ) :
    star (M.stepField T m j t) = M.stepField T m j t := by
  rw [stepField, star_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : t ∈ cell T i
  · rw [Set.indicator_of_mem hi, meanField_star]
  rw [Set.indicator_of_notMem hi, star_zero]

def averaged (M : Bath E a) (hT : 0 < T) (m : ℕ) : Bath E a where
  e := M.e
  unit := M.unit
  field := M.stepField T m
  hermitian j t u v := by
    have hs := M.stepField_star T m j t
    rw [ContinuousLinearMap.star_eq_adjoint] at hs
    simpa only [hs] using (ContinuousLinearMap.adjoint_inner_left (M.stepField T m j t) v u)
  bochner j := by
    apply Finset.stronglyMeasurable_fun_sum (f := fun i =>
      (cell T i).indicator (fun _ => M.meanField T i j)) univ
    exact fun _ _ => stronglyMeasurable_const.indicator measurableSet_Ico
  bound j t := by
    by_cases hi : ∃ i : Fin m, t ∈ cell T i
    · obtain ⟨i,hi⟩ := hi
      rw [M.stepField_cell hT hi]
      exact M.meanField_bound hT i j
    push Not at hi
    rw [stepField, sum_eq_zero (fun i _ => Set.indicator_of_notMem (hi i) _), norm_zero]
    exact (norm_nonneg _).trans (M.bound j t)

end Bath

def Device.averaged (U : Device a) (hT : 0 < T) (m : ℕ) : Device a where
  E := U.E
  bath := U.bath.averaged hT m

#print axioms Bath.stepField_cell
#print axioms Bath.meanField_bound
#print axioms Bath.averaged

end QuantumLearning.Control
