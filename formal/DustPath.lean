import DustVolterra
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence of a trajectory from a contraction on continuous relative positions
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set
open scoped NNReal

structure Small (E : ℝ → ℂ) (T A : ℝ) : Prop where
  duration : 0 ≤ T
  bound : 0 ≤ A
  field : Continuous E
  size : ∀ t ∈ Icc 0 T, ‖E t‖ ≤ A
  small : T^2*A < 1

variable {E : ℝ → ℂ} {T A : ℝ}

abbrev Paths (T : ℝ) := C(Icc 0 T, ℂ)

def liftPath (hT : 0 ≤ T) (x : Paths T) (s : ℝ) := x (projIcc _ _ hT s)

theorem lift_continuous (hT : 0 ≤ T) (x : Paths T) : Continuous (liftPath hT x) :=
  x.continuous.comp continuous_projIcc

theorem lift_inside (hT : 0 ≤ T) (x : Paths T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    liftPath hT x s = x ⟨s,hs⟩ := by rw [liftPath,projIcc_of_mem hT hs]

def Small.advance (h : Small E T A) (b : ℂ) (x : Paths T) : Paths T where
  toFun s := b + evolve E (liftPath h.duration x) s
  continuous_toFun := by
    have hc : Continuous (evolve E (liftPath h.duration x)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (evolve_deriv h.field (lift_continuous h.duration x) t).continuousAt
    exact continuous_const.add (hc.comp continuous_subtypeVal)

theorem Small.contraction (h : Small E T A) (b : ℂ) :
    ContractingWith (⟨T^2*A,mul_nonneg (sq_nonneg _) h.bound⟩ : ℝ≥0) (h.advance b) := by
  refine ⟨NNReal.coe_lt_one.mp h.small,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  refine (ContinuousMap.dist_le (C := T^2*A*dist x y)
    (mul_nonneg (mul_nonneg (sq_nonneg _) h.bound) dist_nonneg)).mpr ?_
  intro t
  change dist (b + evolve E (liftPath h.duration x) t)
      (b + evolve E (liftPath h.duration y) t) ≤ (T^2*A)*dist x y
  rw [dist_add_left,dist_eq_norm]
  refine evolve_distance h.bound dist_nonneg h.field h.size
    (lift_continuous _ _).continuousOn (lift_continuous _ _).continuousOn ?_ t.property
  intro s _
  rw [← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist (projIcc _ _ h.duration s)

theorem Small.from_rest (h : Small E T A) (b : ℂ) :
    ∃ x v, Trajectory vacuum E T x v ∧ x 0 = b ∧ v 0 = 0 := by
  obtain ⟨z,hz⟩ : ∃ z, h.advance b z = z :=
    ⟨_,(h.contraction b).fixedPoint_isFixedPt⟩
  let y := liftPath h.duration z
  let x := fun s => b + evolve E y s
  let v := impulse (forcing E y)
  have hy : Continuous y := lift_continuous _ _
  have he : EqOn x y (Icc 0 T) := by
    intro s hs
    exact (congrArg (fun f : Paths T => f ⟨s,hs⟩) hz).trans (lift_inside _ z hs).symm
  refine ⟨x,v,⟨fun s _ => (evolve_deriv h.field hy s).const_add b,fun s hs => ?_⟩,?_,?_⟩
  · rw [he hs,vacuum,zero_add]
    exact impulse_deriv (forcing_continuous h.field hy) s
  · simp [x,evolve,shear]
  · simp [v,impulse]

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.lift_continuous
#print axioms QuantumLearning.Receiver.Grain.lift_inside
#print axioms QuantumLearning.Receiver.Grain.Small.contraction
#print axioms QuantumLearning.Receiver.Grain.Small.from_rest

