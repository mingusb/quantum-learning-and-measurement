import KerrScattering
import KerrInvert

/-!
# Constructing the inbound and outbound limbs in proper time
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def phaseAt (l : ℝ) := Function.invFunOn (clock l) univ
def pathAt (l t : ℝ) := swing l (phaseAt l t)
def rateAt (l t : ℝ) := 2*phaseAt l t/weight l (phaseAt l t)

variable {l : ℝ}

theorem phase_eval (h : incoming l) (x : ℝ) : phaseAt l (clock l x) = x :=
  invert_value ((increasing_clock h).strictMonoOn _) (mem_univ x)

theorem clock_hit (h : incoming l) {t : ℝ} (ht : t ∈ Icc 0 (clock l (extent l))) :
    clock l (phaseAt l t) = t := by
  have hh := roots_order h
  have hp : 0 < extent l := Real.sqrt_pos.mpr (sub_pos.mpr hh.2.2.2)
  have lc : clock l (-extent l) = 0 := by simp [clock]
  have hc : Continuous (clock l) := continuous_iff_continuousAt.mpr
    (fun x => (clock_rate h x).continuousAt)
  obtain ⟨x,_,he⟩ := intermediate_value_Icc (by linarith : -extent l ≤ extent l)
    hc.continuousOn (show t ∈ Icc (clock l (-extent l)) (clock l (extent l)) from lc.symm ▸ ht)
  rw [← he,phase_eval h]

theorem paths (h : incoming l) {t : ℝ} (ht : t ∈ Icc 0 (clock l (extent l))) :
    HasDerivAt (pathAt l) (rateAt l t) t ∧
    (pathAt l t ^ 2)^2 * (rateAt l t)^2 = radial spin 1 l 0 (pathAt l t) ∧
    horizon spin < pathAt l t := by
  have hc : Continuous (clock l) := continuous_iff_continuousAt.mpr
    (fun x => (clock_rate h x).continuousAt)
  have hd := invert_rate hc.continuousOn ((increasing_clock h).strictMonoOn univ)
    univ_mem (clock_rate h (phaseAt l t)) (weight_pos h _).ne'
  rw [clock_hit h ht] at hd
  refine ⟨?_,swing_equation h _,?_⟩
  · unfold rateAt
    rw [div_eq_mul_inv]
    exact (swing_rate l (phaseAt l t)).comp t hd
  · exact (roots_order h).2.1.trans_le (le_add_of_nonneg_right (sq_nonneg _))

theorem returns (h : incoming l) :
    0 < clock l 0 ∧ clock l 0 < clock l (extent l) ∧
    pathAt l 0 = start ∧ pathAt l (clock l 0) = turn l ∧
    pathAt l (clock l (extent l)) = start ∧
    rateAt l 0 < 0 ∧ rateAt l (clock l 0) = 0 ∧ 0 < rateAt l (clock l (extent l)) := by
  have he := sub_pos.mpr (roots_order h).2.2.2
  have hp : 0 < extent l := Real.sqrt_pos.mpr he
  have hp' : extent l^2 = start-turn l := Real.sq_sqrt he.le
  have lc : clock l (-extent l) = 0 := by simp [clock]
  have hl := increasing_clock h (neg_lt_zero.mpr hp)
  rw [lc] at hl
  have hp₀ : phaseAt l 0 = -extent l := lc ▸ phase_eval h (-extent l)
  refine ⟨hl,increasing_clock h hp,?_⟩
  unfold pathAt rateAt
  rw [hp₀,phase_eval h,phase_eval h]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold swing; linarith
  · simp [swing]
  · unfold swing; linarith
  · exact div_neg_of_neg_of_pos (by linarith) (weight_pos h _)
  · simp
  · exact div_pos (by positivity) (weight_pos h _)

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.phase_eval
#print axioms QuantumLearning.Tidal.Flow.clock_hit
#print axioms QuantumLearning.Tidal.Flow.paths
#print axioms QuantumLearning.Tidal.Flow.returns

