import KerrFragments

/-!
# A continuous interval of breakup speeds satisfies the sufficient condition
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- Speeds are signed fractions of the speed of light, in the merged frame. -/
def smallKick (b : ℝ) : Prop := b^2 < 1/(1+start^2)

variable {b : ℝ}

theorem example_speed : smallKick beta := by norm_num [smallKick,beta,start]

theorem reflected (h : smallKick b) : smallKick (-b) := by simpa [smallKick] using h

theorem slow (h : smallKick b) : b^2 < 1 :=
  lt_trans h (by norm_num [start])

theorem constants_daughter (b : ℝ) :
    (daughter b).e = boost b/invariant ∧ (daughter b).l = 0 ∧
    carter (daughter b) = (start*boost b*b)^2 := by
  obtain ⟨he,hl,_⟩ := constants_merged
  simp only [daughter,times,pushed,carter,he,hl,mul_zero,true_and]
  constructor <;> ring

theorem kick_iff (h : b^2 < 1) :
    carter (daughter b) < 1 ↔ smallKick b := by
  rw [(constants_daughter b).2.2,mul_pow,mul_pow,(boost_props h).2]
  unfold smallKick
  rw [lt_div_iff₀ (by positivity)]
  have hp := sub_pos.mpr h
  field_simp
  constructor <;> intro h' <;> linarith

theorem daughter_energy (h : smallKick b) :
    0.999997 < (daughter b).e ^ 2 ∧ (daughter b).e ^ 2 < 1 := by
  have hi : 0 < invariant := zero_lt_one.trans invariant_pos
  have hs := slow h
  have hp := sub_pos.mpr hs
  have hb : 1 ≤ boost b ^ 2 := by
    rw [(boost_props hs).2,le_div_iff₀ hp]
    nlinarith [sq_nonneg b]
  have hu : boost b ^ 2 < 1.000001 := by
    rw [(boost_props hs).2,div_lt_iff₀ hp]
    unfold smallKick start at h
    linarith only [h]
  rw [(constants_daughter b).1,div_pow]
  constructor
  · apply normalized_energy.1.trans_le
    rw [div_pow,one_pow]
    exact div_le_div_of_nonneg_right hb (sq_nonneg _)
  · rw [div_lt_iff₀ (by positivity),mass_identity]
    linarith only [gap_range.1,hu]

theorem daughter_permit (h : smallKick b) :
    Permit spin start (daughter b).e (daughter b).l (carter (daughter b)) := by
  have hs := slow h
  obtain ⟨he,hl,_⟩ := constants_daughter b
  have hi : 0 < invariant := zero_lt_one.trans invariant_pos
  have hb := (boost_props hs).1
  refine ⟨by norm_num [spin],by norm_num [start],by rw [he]; positivity,?_,
    sq_nonneg _,?_⟩
  · unfold start
    linarith only [(daughter_energy h).1]
  · simpa [hl] using ((kick_iff hs).mpr h).le

theorem example_carter :
    carter (daughter beta) = 14440000 / 999999999999 ∧
    carter (daughter beta) < 1.45/10^5 := by
  rw [(constants_daughter beta).2.2,mul_pow,mul_pow,(boost_props (slow example_speed)).2]
  norm_num [start,beta]

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.example_speed
#print axioms QuantumLearning.Tidal.Flow.reflected
#print axioms QuantumLearning.Tidal.Flow.slow
#print axioms QuantumLearning.Tidal.Flow.constants_daughter
#print axioms QuantumLearning.Tidal.Flow.kick_iff
#print axioms QuantumLearning.Tidal.Flow.daughter_energy
#print axioms QuantumLearning.Tidal.Flow.daughter_permit
#print axioms QuantumLearning.Tidal.Flow.example_carter

