import KerrMerge

/-!
# Two opposite normal impulses with exact four-momentum conservation
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def beta : ℝ := 1/10^6
def boost (b : ℝ) := 1 / Real.sqrt (1-b^2)
def pushed (b : ℝ) : Momentum := ⟨merged.e,merged.l,merged.p,b⟩
def daughter (b : ℝ) := times (boost b) (pushed b)
def mass (m b : ℝ) := m*invariant / boost b

variable {b : ℝ}

theorem boost_props (h : b^2 < 1) : 0 < boost b ∧ boost b ^ 2 = 1/(1-b^2) := by
  have hp := sub_pos.mpr h
  unfold boost
  exact ⟨by positivity,by rw [div_pow,one_pow,Real.sq_sqrt hp.le]⟩

theorem boost_neg (b : ℝ) : boost (-b) = boost b := by simp [boost]

theorem pushed_norm (b : ℝ) : normSq (pushed b) = -1+b^2 := by
  have h := falls_merged.shell
  unfold normSq at h
  rw [constants_merged.2.2.1] at h
  simp only [normSq,pushed]
  linarith only [h]

theorem daughter_state (h : b^2 < 1) : Falls (daughter b) := by
  have ⟨hp,he⟩ := boost_props h
  unfold daughter
  refine ⟨?_,?_,?_⟩
  · rw [scale_sq,pushed_norm,he]
    field_simp [sub_pos.mpr h]
    ring
  · rw [(scale_sign _ _).2]
    exact mul_pos hp falls_merged.future
  · rw [(scale_sign _ _).1]
    exact mul_neg_of_pos_of_neg hp falls_merged.inwards

theorem counts_mass {m : ℝ} (hm : 0 < m) (h : b^2 < 1) :
    0 < mass m b ∧ mass m (-b) = mass m b := by
  have hi : 0 < invariant := zero_lt_one.trans invariant_pos
  have hp := (boost_props h).1
  unfold mass
  rw [boost_neg]
  exact ⟨by positivity,rfl⟩

theorem conserve (m : ℝ) (h : b^2 < 1) :
    plus (times (mass m b) (daughter b)) (times (mass m (-b)) (daughter (-b))) =
    plus (times m (source 6)) (times m (source (-6))) := by
  have hp := (boost_props h).1
  have hi : 0 < invariant := zero_lt_one.trans invariant_pos
  ext <;> simp only [mass,daughter,pushed,times,merged,plus,total,boost_neg,source] <;>
    field_simp <;> ring

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.boost_props
#print axioms QuantumLearning.Tidal.Flow.boost_neg
#print axioms QuantumLearning.Tidal.Flow.pushed_norm
#print axioms QuantumLearning.Tidal.Flow.daughter_state
#print axioms QuantumLearning.Tidal.Flow.counts_mass
#print axioms QuantumLearning.Tidal.Flow.conserve

