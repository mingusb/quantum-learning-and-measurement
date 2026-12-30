import WordDistanceDecision

/-!
# The converse bound on the affinity at a given error
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


open Receiver.Decision

theorem Record.err_lower {d : Record} (hd : d.valid) :
    (1-d.h)^2 ≤ 4*d.err*(1-d.err) := by
  let m := fun i => min (d.p i) (d.q i)
  let M := fun i => max (d.p i) (d.q i)
  have hm (i) : 0 ≤ m i := le_min (hd.1.1 i) (hd.2.1 i)
  have hM (i) : 0 ≤ M i := (hd.1.1 i).trans (le_max_left _ _)
  have he (i) : m i + M i = d.p i + d.q i := min_add_max _ _
  have hP : ∑ i, m i = 2*d.err := by
    change (∑ i, m i) = 2*((∑ i, m i)/2)
    ring
  have hQ : ∑ i, M i = 2*(1-d.err) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hd.1.2,hd.2.2,hP] at h
    linarith only [h]
  have h1 : 1-d.h = ∑ i, Real.sqrt (m i) * Real.sqrt (M i) := by
    rw [Record.h,distSq,sub_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (d.p i) (d.q i) with h | h
    · rw [show m i = _ from min_eq_left h,show M i = _ from max_eq_right h]
    · rw [show m i = _ from min_eq_right h,show M i = _ from max_eq_left h,mul_comm]
  rw [h1]
  refine (pow_le_pow_left₀ (by positivity)
    (Real.sum_sqrt_mul_sqrt_le Finset.univ hm hM) 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hm i)),
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hM i)),hP,hQ]
  exact le_of_eq (by ring)

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.Record.err_lower

