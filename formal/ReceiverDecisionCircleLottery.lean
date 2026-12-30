import ReceiverDecisionCircleMixing

/-!
# Closure of the decision bounds under finite independent lotteries
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open QuantumLearning.Receiver.Grain

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E]

theorem root_distance {p q : A → ℝ} (hp : Law p) (hq : Law q) :
    ‖root p - root q‖^2 = 2-2*affinity p q := by
  rw [norm_sub_sq_real,hp.unit,hq.unit,affinity_inner]
  ring

def lottery {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (R S : Sensor E A) : Sensor E A where
  law x := combine w (R.law x) (S.law x)
  normalized x := combined_law hw (R.normalized x) (S.normalized x)
  chord x y := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [root_distance (combined_law hw (R.normalized x) (S.normalized x))
      (combined_law hw (R.normalized y) (S.normalized y))]
    have a := pow_le_pow_left₀ (norm_nonneg _) (R.chord x y) 2
    have b := pow_le_pow_left₀ (norm_nonneg _) (S.chord x y) 2
    rw [root_distance (R.normalized x) (R.normalized y)] at a
    rw [root_distance (S.normalized x) (S.normalized y)] at b
    linarith only [mul_le_mul_of_nonneg_left a hw.1,
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hw.2),
      combine_affinity hw (R.normalized x) (R.normalized y) (S.normalized x) (S.normalized y)]

variable [NormedSpace ℝ E]

inductive Lab : Sensor E Bool → Prop
  | fixed {R} (h : apparatus.{0} R) : Lab R
  | choose {R S} {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
      (hr : Lab R) (hs : Lab S) : Lab (lottery hw R S)

theorem all_centered {R : Sensor E Bool} (h : Lab R) : centered R := by
  induction h with
  | fixed hh => exact centered_of_apparatus hh
  | @choose R S w hw _ _ a b =>
    intro x y
    have h1 := mul_le_mul_of_nonneg_left (a x y) hw.1
    have h2 := mul_le_mul_of_nonneg_left (b x y) (sub_nonneg.mpr hw.2)
    simp only [signs,lottery,combine] at *
    linarith only [h1,h2]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.root_distance
#print axioms QuantumLearning.Receiver.Decision.all_centered

