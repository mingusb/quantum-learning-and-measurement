import KerrRoundTrip
import KerrCovector

/-!
# Both ballistic controls start with precisely the colliding momenta
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def rootRad (l : ℝ) := Real.sqrt (radial spin 1 l 0 start)
def source (l : ℝ) : Momentum := ⟨1,l,-rootRad l / delta,0⟩

/-- Time orientation is checked at the common event outside the ergoregion. -/
structure Falls (u : Momentum) : Prop where
  shell : normSq u = -1
  future : 0 < futureTime u
  inwards : radialSpeed u < 0

variable {l : ℝ}

theorem root_sq (h : incoming l) : rootRad l ^ 2 = radial spin 1 l 0 start :=
  Real.sq_sqrt (exterior_allowed h (roots_order h).2.2.2).le

theorem root_pos (h : incoming l) : 0 < rootRad l :=
  Real.sqrt_pos.mpr (exterior_allowed h (roots_order h).2.2.2)

theorem radial_start (l : ℝ) : radialSpeed (source l) = -rootRad l / start^2 := by
  have hd := metric_gaps.1
  simp only [radialSpeed,source]
  field_simp

theorem incoming_state (h : incoming l) : Falls (source l) := by
  have hd := metric_gaps.1
  refine ⟨(shell_iff _).mpr ?_,?_,?_⟩
  · simp only [source,carter,mul_zero,show (0:ℝ)^2=0 by norm_num]
    rw [← root_sq h]
    field_simp
  · rcases h with rfl|rfl <;> norm_num [futureTime,source,delta,start,spin]
  · rw [radial_start]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (root_pos h)) (by norm_num [start])

theorem same_momentum (h : incoming l) :
    pathAt l 0 = start ∧ rateAt l 0 = radialSpeed (source l) := by
  obtain ⟨a,b,c,_,_,d,_⟩ := returns h
  have eq := (paths h (left_mem_Icc.mpr (a.trans b).le)).2.1
  rw [c,← root_sq h] at eq
  have p := root_pos h
  refine ⟨c,?_⟩
  rw [radial_start,eq_div_iff (by norm_num [start])]
  have hs : rateAt l 0 * start^2 < 0 :=
    mul_neg_of_neg_of_pos d (by norm_num [start])
  have ht : (rateAt l 0 * start^2)^2 = rootRad l ^ 2 := by
    rw [mul_pow,mul_comm,eq]
  nlinarith [sq_nonneg (rateAt l 0 * start^2 + rootRad l)]

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.root_sq
#print axioms QuantumLearning.Tidal.Flow.root_pos
#print axioms QuantumLearning.Tidal.Flow.radial_start
#print axioms QuantumLearning.Tidal.Flow.incoming_state
#print axioms QuantumLearning.Tidal.Flow.same_momentum

