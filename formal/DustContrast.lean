import DustAcceleration

/-!
# A causal comparison of trajectories with the same initial data
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set

/-- Relative separation x and velocity v in a common transverse frame.
The function B gives all other relative accelerations in both histories. -/
structure Trajectory (B : ℝ → ℂ → ℂ → ℂ) (E : ℝ → ℂ) (T : ℝ)
    (x v : ℝ → ℂ) : Prop where
  position : ∀ t ∈ Icc 0 T, HasDerivAt x (v t) t
  acceleration : ∀ t ∈ Icc 0 T, HasDerivAt v (B t (x t) (v t) + pull (E t) (x t)) t

theorem changed_positions {B : ℝ → ℂ → ℂ → ℂ} {E F x v y u : ℝ → ℂ}
    {T : ℝ} (hT : 0 < T) (h : Trajectory B E T x v) (g : Trajectory B F T y u)
    (hx : x 0 = y 0) (hv : v 0 = u 0) (hn : x 0 ≠ 0) (he : E 0 ≠ F 0) :
    ∃ δ ∈ Ioc 0 T, ∀ t ∈ Ioc 0 δ, x t ≠ y t := by
  have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have ha := (h.acceleration 0 ht).sub (g.acceleration 0 ht)
  rw [← hx,← hv,add_sub_add_left_eq_sub] at ha
  have hi : pull (E 0) (x 0) - pull (F 0) (x 0) ≠ 0 := by
    rw [pull,pull,← sub_mul]
    exact pull_ne (sub_ne_zero.mpr he) hn
  obtain ⟨δ,hδ,hl⟩ := separate_vector (x := x-y) (v := v-u) hT
    (fun t ht => (h.position t ht).sub (g.position t ht)) (sub_eq_zero.mpr hv) ha hi
  exact ⟨δ,hδ,fun t ht hh => hl t ht ((sub_eq_zero.mpr hh).trans (sub_eq_zero.mpr hx).symm)⟩

def vacuum : ℝ → ℂ → ℂ → ℂ := fun _ _ _ => 0
def absent : ℝ → ℂ := fun _ => 0

theorem unforced (b : ℂ) (T : ℝ) :
    Trajectory vacuum absent T (fun _ => b) (fun _ => 0) := by
  refine ⟨fun t _ => hasDerivAt_const t b,fun t _ => ?_⟩
  simpa only [vacuum,absent,pull,zero_mul,zero_add] using hasDerivAt_const t (0:ℂ)

theorem changed_from_rest {E x v : ℝ → ℂ} {T : ℝ}
    (hT : 0 < T) (h : Trajectory vacuum E T x v) (hn : x 0 ≠ 0)
    (hv : v 0 = 0) (he : E 0 ≠ 0) :
    ∃ δ ∈ Ioc 0 T, ∀ t ∈ Ioc 0 δ, x t ≠ x 0 :=
  changed_positions hT h (unforced _ _) rfl hv hn he

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.changed_positions
#print axioms QuantumLearning.Receiver.Grain.unforced
#print axioms QuantumLearning.Receiver.Grain.changed_from_rest

