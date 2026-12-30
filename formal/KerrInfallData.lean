import KerrExperiment
import KerrTimeBounds

/-!
# Uniform bounds on the constants of motion up to the example recoil speed
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def binding (u : Momentum) := (1-u.e^2)/2

structure Example (u : Momentum) : Prop extends Drop u where
  bound : binding u ∈ Icc 0.00000124653 0.00000124654
  small : carter u ≤ 0.000015

theorem binding_bounds {u : Momentum} {g : ℝ} (e : u.e^2 = g / invariant^2)
    (h : g ∈ Icc 1 1.0000000000011) :
    binding u ∈ Icc 0.00000124653 0.00000124654 := by
  have hi := invariant_pos
  have hlo : 1.000001246536576^2 < invariant^2 := by nlinarith [invariant_range.1.1]
  have hhi : invariant^2 < 1.000001246536578^2 := by nlinarith [invariant_range.1.2]
  have hp : 0 < invariant^2 := by linarith
  have hl : 1 - 2 * 0.00000124654 ≤ g / invariant^2 := by
    rw [le_div_iff₀ hp]
    linarith only [h.1,hhi]
  have hu : g / invariant^2 ≤ 1 - 2 * 0.00000124653 := by
    rw [div_le_iff₀ hp]
    linarith only [h.2,hlo]
  unfold binding
  rw [e]
  constructor <;> linarith only [hl,hu]

theorem merged_data : Example merged := by
  refine ⟨merged_drop,binding_bounds (g:=1) ?_ (by constructor <;> norm_num),?_⟩
  · rw [constants_merged.1,div_pow,one_pow]
  · rw [constants_merged.2.2.2]
    norm_num

theorem fragment_data {b : ℝ} (h : |b| ≤ beta) : Example (daughter b) := by
  have hs : b^2 ≤ beta^2 := by simpa using pow_le_pow_left₀ (abs_nonneg b) h 2
  have hk : smallKick b := lt_of_le_of_lt hs example_speed
  have hp := sub_pos.mpr (slow hk)
  have hg : boost b^2 ∈ Icc 1 1.0000000000011 := by
    rw [(boost_props (slow hk)).2]
    constructor
    · rw [le_div_iff₀ hp]
      linarith only [sq_nonneg b]
    · rw [div_le_iff₀ hp]
      unfold beta at hs
      linarith only [hs]
  refine ⟨daughter_drop hk,binding_bounds ?_ hg,?_⟩
  · rw [(constants_daughter b).1,div_pow]
  · rw [(constants_daughter b).2.2,mul_pow,mul_pow]
    calc
      _ ≤ start^2 * 1.0000000000011 * beta^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg.2 (sq_nonneg _)) hs
          (sq_nonneg _) (by positivity)
      _ ≤ 0.000015 := by norm_num [start,beta]

end QuantumLearning.Tidal.Flow.Timing

#print axioms QuantumLearning.Tidal.Flow.Timing.binding_bounds
#print axioms QuantumLearning.Tidal.Flow.Timing.merged_data
#print axioms QuantumLearning.Tidal.Flow.Timing.fragment_data

