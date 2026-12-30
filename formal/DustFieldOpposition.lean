import DustFieldPointwise

/-!
# Opposite pairs cancel through snap
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

variable {ι : Type*}

lemma reverse_scalars (r v a : XYZ) :
    sqDist (-r) = sqDist r ∧ radial (-r) (-v) = radial r v ∧
      radialRate (-r) (-v) (-a) = radialRate r v a := by
  refine ⟨?_,?_,?_⟩ <;> funext t <;>
    simp [sqDist,radial,radialRate]

lemma reverse_jerk (p q : ℝ) (r v : XYZ) (k : Fin 3) (t : ℝ) :
    p * jerk q r v k t = -(q * jerk p (-r) (-v) k t) := by
  obtain ⟨hd,hv,_⟩ := reverse_scalars r v 0
  simp only [jerk,hd,hv,Pi.neg_apply]
  ring

lemma reverse_snap (p q : ℝ) (r v a : XYZ) (k : Fin 3) (t : ℝ) :
    p * snap q r v a k t = -(q * snap p (-r) (-v) (-a) k t) := by
  obtain ⟨hd,hv,ha⟩ := reverse_scalars r v a
  simp only [snap,hd,hv,ha,Pi.neg_apply]
  ring

lemma cancel_pairs [DecidableEq ι] (s : Finset ι) (m : ι → ℝ) (f : ι → ι → ℝ)
    (h : ∀ i j, m i * f i j = -(m j * f j i)) :
    (∑ i ∈ s, m i * ∑ j ∈ s.erase i, f i j) = 0 := by
  have eq : (∑ i ∈ s, m i * ∑ j ∈ s.erase i, f i j) =
      ∑ i ∈ s, ∑ j ∈ s, m i * f i j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum,Finset.sum_erase_eq_sub hi]
    have hz : m i * f i i = 0 := by linarith only [h i i]
    rw [hz,sub_zero]
  rw [eq]
  have he : (∑ i ∈ s, ∑ j ∈ s, m i * f i j) = -(∑ i ∈ s, ∑ j ∈ s, m i * f i j) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => h i j
  linarith only [he]

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.reverse_scalars
#print axioms QuantumLearning.Receiver.Grain.Field.reverse_jerk
#print axioms QuantumLearning.Receiver.Grain.Field.reverse_snap
#print axioms QuantumLearning.Receiver.Grain.Field.cancel_pairs

