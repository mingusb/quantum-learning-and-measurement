import DustPolarizations

/-!
# Motion due to earlier emission at every nonzero aspect
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1200000
namespace Orbit
variable (o : Orbit)

/-- Nondegenerate source, seen away from the edge-on direction. -/
structure Active : Prop where
  radius : o.radius ≠ 0
  frequency : o.omega ≠ 0
  coupling : o.weight ≠ 0
  projection : o.aspect ≠ 0

theorem radiative (h : o.Active) (t : ℝ) : o.incident t ≠ 0 := by
  apply norm_pos_iff.mp
  refine lt_of_lt_of_le ?_ (o.minimum_amplitude t)
  have ha : o.strength ≠ 0 := by
    unfold strength
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h.coupling)
      (pow_ne_zero 2 h.radius)) (pow_ne_zero 4 h.frequency)
  exact mul_pos (abs_pos.mpr ha) (abs_pos.mpr (mul_ne_zero (by norm_num) h.projection))

variable {B : ℝ → ℂ → ℂ → ℂ} {F x v y u : ℝ → ℂ} {T : ℝ}

theorem separates (ho : o.Active) (h : Trajectory B (F + o.incident) T x v)
    (g : Trajectory B F T y u) (hT : 0 < T) (hx : x T ≠ 0) :
    ∃ a ∈ Ico 0 T, ∀ s ∈ Ioo a T, x s ≠ y s :=
  earlier_motion h g ⟨hT,le_rfl⟩ hx (by
    simpa only [Pi.add_apply,ne_eq,add_eq_left] using o.radiative ho T)

theorem finite (ho : o.Active) (h : Trajectory B (F + o.incident) T x v)
    (g : Trajectory B F T y u) (hx : ∀ t ∈ Icc 0 T, x t ≠ 0) :
    (coincidences x y T).Finite :=
  finite_matches h g hx (fun t _ => by
    simpa only [Pi.add_apply,ne_eq,add_eq_left] using o.radiative ho t)

theorem retarded_history (ho : o.Active) (hd : 0 < o.delay) (hT : 0 < T)
    (h : Trajectory B o.incident T x v) (g : Trajectory B absent T y u) (hx : x T ≠ 0) :
    Radiates o.source o.incident ∧
    ∃ a ∈ Ico 0 T, ∀ t ∈ Ioo a T, o.epoch+t-o.delay < o.epoch+t ∧ x t ≠ y t := by
  have hw := earlier_motion h g (show T ∈ Ioc 0 T from ⟨hT,le_rfl⟩) hx (o.radiative ho T)
  obtain ⟨a,ha,hs⟩ := hw
  exact ⟨o.radiates,a,ha,fun t ht => ⟨sub_lt_self _ hd,hs t ht⟩⟩

end Orbit

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.Orbit.radiative
#print axioms QuantumLearning.Receiver.Grain.Orbit.separates
#print axioms QuantumLearning.Receiver.Grain.Orbit.finite
#print axioms QuantumLearning.Receiver.Grain.Orbit.retarded_history

