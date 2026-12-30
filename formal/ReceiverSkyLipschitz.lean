import ReceiverSkyIncrement

/-!
# A uniform error proportional to the chord between two orbital phases
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

variable {T t A c : ℝ} {E F G : ℝ → ℂ} {x y v u : ℝ → ℂ} {z : ℂ}
  (e : Small E T A) (f : Small F T A) (g : Small G T A)
  (hs : T^2*A ≤ 1/2) (hc : 0 ≤ c) (hd : ∀ s, E s - F s = c • G s)
  (h : Trajectory vacuum E T x v) (hx : x 0 = z) (hv : v 0 = 0)
  (k : Trajectory vacuum F T y u) (hy : y 0 = z) (hu : u 0 = 0)
include e f g hs hc hd h hx hv k hy hu

theorem displacement_gap (ht : t ∈ Icc 0 T) :
    ‖x t-y t‖ ≤ 4*(T^2*A)*c*‖z‖ := by
  let R := restrictPath h - restrictPath k
  have hd0 : ∀ s ∈ Icc 0 T, ‖(x-y) s‖ ≤ ‖R‖ :=
    fun s h0 => R.norm_coe_le_norm ⟨s,h0⟩
  have ha := mul_nonneg (sq_nonneg T) e.bound
  have hm : ‖R‖ ≤ T^2*A*‖R‖+c*(T^2*A*(2*‖z‖)) := by
    refine (R.norm_le (by positivity)).mpr fun a => ?_
    change ‖x a-y a‖ ≤ _
    rw [evolve_increment e.field f.field hd h hx hv k hy hu a.property]
    refine (norm_add_le _ _).trans (add_le_add
      (evolve_bound e.bound (by positivity) e.size hd0 a.property) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (evolve_bound g.bound (by positivity)
      g.size (f.separation_bound hs k hy hu) a.property) hc
  exact (hd0 t ht).trans (by linarith only [hm,mul_le_mul_of_nonneg_right hs (norm_nonneg R)])

theorem displacement_residual (ht : t ∈ Icc 0 T) :
    ‖x t-y t-c • pull (shear G t) z‖ ≤ 6*(T^2*A)^2*c*‖z‖ := by
  have ha := mul_nonneg (sq_nonneg T) e.bound
  have hd0 : ∀ s ∈ Icc 0 T, ‖(x-y) s‖ ≤ 4*(T^2*A)*c*‖z‖ :=
    fun _ h0 => displacement_gap e f g hs hc hd h hx hv k hy hu h0
  rw [evolve_increment e.field f.field hd h hx hv k hy hu ht,← evolve_constant,
    add_sub_assoc,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  have d := evolve_distance (K:=(T^2*A)*(2*‖z‖)) g.bound (by positivity) g.field g.size (path_continuous k)
    (continuousOn_const (c:=z)) (fun _ h0 => trajectory_size f hs k hy hu h0) ht
  exact (add_le_add (evolve_bound e.bound (by positivity) e.size hd0 ht)
    (mul_le_mul_of_nonneg_left d hc)).trans_eq (by ring)

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.displacement_gap
#print axioms QuantumLearning.Receiver.Decision.Sky.displacement_residual
