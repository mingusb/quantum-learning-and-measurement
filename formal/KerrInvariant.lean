import KerrImpulse

/-!
# Invariant mass and relative speed of the two incoming streams
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def invariant := Real.sqrt (1+normSq gap/4)
def total := plus (source 6) (source (-6))

theorem gap_square :
    normSq gap / 4 = delta/start^2 * gap.p^2/4 + 36*(start-2)/(start*delta) := by
  have ge : gap.e = 0 := by norm_num [gap,diff,source]
  have gl : gap.l = 12 := by norm_num [gap,diff,source]
  have gz : gap.z = 0 := by norm_num [gap,diff,source]
  unfold normSq
  rw [ge,gl,gz]
  unfold delta spin start
  ring

theorem gap_range :
    normSq gap/4 ∈ Ioo 0.0000024930747076 0.0000024930747081 := by
  have hp := mismatch.1
  have hl := mismatch_small
  have hsq : gap.p^2 < (4/10^8)^2 := by nlinarith
  have hu : delta/start^2 < 1 := by norm_num [delta,start,spin]
  have hd : 0 < delta/start^2 := by norm_num [delta,start,spin]
  have hlo := mul_nonneg hd.le (sq_nonneg gap.p)
  have hhi := (mul_le_mul_of_nonneg_right hu.le (sq_nonneg gap.p)).trans_lt
    (show 1*gap.p^2 < (4/10^8)^2 by simpa using hsq)
  have hc : 36*(start-2)/(start*delta) ∈ Ioo 0.0000024930747076 0.0000024930747077 :=
    by norm_num [delta,start,spin]
  rw [gap_square]
  constructor
  · linarith only [hlo,hc.1]
  · linarith only [hhi,hc.2]

theorem mass_identity : invariant^2 = 1+normSq gap/4 :=
  Real.sq_sqrt (by linarith [gap_range.1])

theorem invariant_pos : 1 < invariant := by
  have h : 0 ≤ invariant := Real.sqrt_nonneg _
  nlinarith [mass_identity,gap_range.1]

theorem invariant_range :
    invariant ∈ Ioo 1.000001246536576 1.000001246536578 ∧ invariant^2-1 < 3/10^6 := by
  have h := mass_identity
  obtain ⟨hl,hu⟩ := gap_range
  have hp := invariant_pos
  refine ⟨⟨?_,?_⟩,?_⟩ <;> nlinarith

theorem total_norm : normSq total = -4*invariant^2 := by
  have h := parallelogram (source 6) (source (-6))
  rw [(incoming_state (.inl rfl)).shell,(incoming_state (.inr rfl)).shell] at h
  change normSq total + normSq gap = _ at h
  linarith only [h,mass_identity]

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.gap_square
#print axioms QuantumLearning.Tidal.Flow.gap_range
#print axioms QuantumLearning.Tidal.Flow.mass_identity
#print axioms QuantumLearning.Tidal.Flow.invariant_pos
#print axioms QuantumLearning.Tidal.Flow.invariant_range
#print axioms QuantumLearning.Tidal.Flow.total_norm

