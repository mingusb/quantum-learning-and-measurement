import DustFieldOpposition

/-!
# The barycentre frame for the entire fourth derivative
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

variable {ι : Type*}

lemma project_cancel (s : Finset ι) (m : ι → ℝ) (x : ι → XYZ) (b : Basis) (t : ℝ)
    (hh : ∀ k, (∑ i ∈ s, m i * x i k t) = 0) :
    dipole s (fun i => (m i:ℂ)) (fun i => project b (x i) t) = 0 := by
  simp only [dipole,project,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have he := congrArg Complex.ofReal (hh k)
  rw [Complex.ofReal_sum,Complex.ofReal_zero] at he
  simp only [Complex.ofReal_mul] at he
  calc
    _ = b k * ∑ i ∈ s, (m i:ℂ)*x i k t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = 0 := by rw [he,mul_zero]

variable [DecidableEq ι]

theorem jerk_balance (s : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (b : Basis) (t : ℝ) :
    dipole s (fun i => (m i:ℂ)) (fun i => project b (rates s m x v i) t) = 0 := by
  refine project_cancel s m _ b t fun k => ?_
  refine cancel_pairs s m (fun i j => jerk (m j) (x j-x i) (v j-v i) k t) ?_
  intro i j
  simpa only [neg_sub] using reverse_jerk (m i) (m j) (x j-x i) (v j-v i) k t

theorem snap_balance (s : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (b : Basis) (t : ℝ) :
    dipole s (fun i => (m i:ℂ)) (fun i => project b (changes s m x v i) t) = 0 := by
  refine project_cancel s m _ b t fun k => ?_
  refine cancel_pairs s m (fun i j =>
    snap (m j) (x j-x i) (v j-v i) (planets s m x j - planets s m x i) k t) ?_
  intro i j
  simpa only [neg_sub] using reverse_snap (m i) (m j) (x j-x i) (v j-v i)
    (planets s m x j - planets s m x i) k t

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.project_cancel
#print axioms QuantumLearning.Receiver.Grain.Field.jerk_balance
#print axioms QuantumLearning.Receiver.Grain.Field.snap_balance

