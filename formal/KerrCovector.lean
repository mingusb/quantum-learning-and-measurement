import KerrTurning

/-!
# Equatorial mass shell, Killing energy and covariant radial momentum
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- Covariant momentum per unit rest mass at the equator. The components are
−p_t, p_φ, p_r and the signed component along the unit normal, p_θ / r. -/
@[ext] structure Momentum where
  e : ℝ
  l : ℝ
  p : ℝ
  z : ℝ

def times (b : ℝ) (u : Momentum) : Momentum :=
  ⟨b*u.e,b*u.l,b*u.p,b*u.z⟩
def plus (u v : Momentum) : Momentum :=
  ⟨u.e+v.e,u.l+v.l,u.p+v.p,u.z+v.z⟩
def diff (u v : Momentum) : Momentum :=
  ⟨u.e-v.e,u.l-v.l,u.p-v.p,u.z-v.z⟩
def carter (u : Momentum) := (start*u.z)^2
def delta := start^2 - 2*start + spin^2
def normSq (u : Momentum) : ℝ :=
  ((u.l-spin*u.e)^2 - ((start^2+spin^2)*u.e-spin*u.l)^2/delta +
    delta*u.p^2)/start^2 + u.z^2
def radialSpeed (u : Momentum) := delta*u.p/start^2
def futureTime (u : Momentum) :=
  (((start^2+spin^2)^2-spin^2*delta)*u.e-2*spin*start*u.l)/(start^2*delta)

theorem metric_gaps : 0 < delta ∧ start^2/2 < delta ∧ delta < start^2 := by
  norm_num [delta,start,spin]

theorem shell_identity (u : Momentum) :
    start^2*delta*(normSq u + 1) =
      (delta*u.p)^2 - radial spin u.e u.l (carter u) start := by
  have h := metric_gaps.1
  have hR : 0 < start := by norm_num [start]
  unfold normSq radial carter
  field_simp
  unfold delta
  ring

theorem shell_iff (u : Momentum) :
    normSq u = -1 ↔ (delta*u.p)^2 = radial spin u.e u.l (carter u) start := by
  have h := shell_identity u
  have hp : 0 < start^2*delta := by have := metric_gaps.1; norm_num [start]; positivity
  conv_rhs => rw [← sub_eq_zero,← h,mul_eq_zero,or_iff_right hp.ne']
  constructor <;> intro h' <;> linarith

theorem scale_sq (b : ℝ) (u : Momentum) : normSq (times b u) = b^2*normSq u := by
  simp only [normSq,times]
  ring

theorem parallelogram (u v : Momentum) :
    normSq (plus u v) + normSq (diff u v) = 2*normSq u + 2*normSq v := by
  simp only [normSq,plus,diff]
  ring

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.metric_gaps
#print axioms QuantumLearning.Tidal.Flow.shell_identity
#print axioms QuantumLearning.Tidal.Flow.shell_iff
#print axioms QuantumLearning.Tidal.Flow.scale_sq
#print axioms QuantumLearning.Tidal.Flow.parallelogram

