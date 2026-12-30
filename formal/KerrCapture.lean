import KerrWindow
import KerrPassage

/-!
# Every permitted outgoing radial path crosses, including both daughters
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- The geodesic continuation starts at the event with the stated initial
four-momentum. Only the exterior equations enter the universal result. -/
def Captured (u : Momentum) : Prop :=
  Falls u ∧ 0 < u.e - spin*u.l/(2*horizon spin) ∧
  ∀ (r v s : ℝ → ℝ), v 0 = radialSpeed u →
    Flight spin start u.e u.l (carter u) r v s → Passes spin start r v

theorem criterion {u : Momentum} (h : Falls u)
    (p : Permit spin start u.e u.l (carter u)) : Captured u :=
  ⟨h,future_generator p,fun _ _ _ _ f => enters p f⟩

theorem captured_merged : Captured merged :=
  criterion falls_merged merged_permit

theorem captured_daughter {b : ℝ} (h : smallKick b) : Captured (daughter b) :=
  criterion (daughter_state (slow h)) (daughter_permit h)

theorem contact {b m : ℝ} (hm : 0 < m) (h : smallKick b) :
    0 < mass m b ∧ mass m (-b) = mass m b ∧
    plus (times (mass m b) (daughter b)) (times (mass m (-b)) (daughter (-b))) =
      plus (times m (source 6)) (times m (source (-6))) ∧
    Captured (daughter b) ∧ Captured (daughter (-b)) := by
  obtain ⟨hp,he⟩ := counts_mass hm (slow h)
  exact ⟨hp,he,conserve m (slow h),captured_daughter h,captured_daughter (reflected h)⟩

theorem speed_interval {b : ℝ} (h : |b| * 299792.458 ≤ 78.8927) : smallKick b := by
  have h₁ : |b| ≤ 78.8927 / 299792.458 := (le_div_iff₀ (by norm_num)).mpr h
  have h₂ := pow_le_pow_left₀ (abs_nonneg b) h₁ 2
  rw [sq_abs] at h₂
  exact h₂.trans_lt (by norm_num [start])

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.criterion
#print axioms QuantumLearning.Tidal.Flow.captured_merged
#print axioms QuantumLearning.Tidal.Flow.captured_daughter
#print axioms QuantumLearning.Tidal.Flow.contact
#print axioms QuantumLearning.Tidal.Flow.speed_interval

