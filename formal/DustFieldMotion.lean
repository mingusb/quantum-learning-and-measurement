import DustQuadrupole

/-!
# Radiated strain and tidal field of one projected mass
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


structure Track where
  z : ℝ → ℂ
  v : ℝ → ℂ
  a : ℝ → ℂ
  j : ℝ → ℂ
  s : ℝ → ℂ

structure Regular (x : Track) : Prop where
  position : ∀ t, HasDerivAt x.z (x.v t) t
  velocity : ∀ t, HasDerivAt x.v (x.a t) t
  acceleration : ∀ t, HasDerivAt x.a (x.j t) t
  jerk : ∀ t, HasDerivAt x.j (x.s t) t

def moment (m : ℂ) (x : Track) (t : ℝ) := m * (x.z t)^2
def first (m : ℂ) (x : Track) (t : ℝ) := 2*m*(x.z t*x.v t)
def strain (m : ℂ) (x : Track) (t : ℝ) := 2*m*((x.v t)^2 + x.z t*x.a t)
def third (m : ℂ) (x : Track) (t : ℝ) := 2*m*(3*x.v t*x.a t + x.z t*x.j t)
def field (m : ℂ) (x : Track) (t : ℝ) :=
  m*(x.z t*x.s t + 4*x.v t*x.j t + 3*(x.a t)^2)

theorem single {x : Track} (h : Regular x) (m : ℂ) (t : ℝ) :
    HasDerivAt (moment m x) (first m x t) t ∧
    HasDerivAt (first m x) (strain m x t) t ∧
    HasDerivAt (strain m x) (third m x t) t ∧
    HasDerivAt (third m x) (2 * field m x t) t := by
  have hz := h.position t
  have hv := h.velocity t
  have ha := h.acceleration t
  have hj := h.jerk t
  refine ⟨?_,?_,?_,?_⟩
  · convert (hz.mul hz).const_mul m using 1
    · funext u; simp only [moment,pow_two,Pi.mul_apply]
    · unfold first; ring
  · convert (hz.mul hv).const_mul (2*m) using 1
    · rfl
    · unfold strain; ring
  · convert ((hv.mul hv).fun_add (hz.mul ha)).const_mul (2*m) using 1
    · funext u; simp only [strain,pow_two,Pi.mul_apply]
    · unfold third; ring
  · have hw := ((hv.mul ha).const_mul (3:ℂ)).fun_add (hz.mul hj)
    convert hw.const_mul (2*m) using 1
    · funext u
      simp only [third,Pi.mul_apply]
      ring
    · unfold field; ring

theorem single_radiates {x : Track} (h : Regular x) (m : ℂ) :
    Radiates (moment m x) (field m x) :=
  ⟨⟨first m x,strain m x,third m x,single h m⟩⟩

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.single
#print axioms QuantumLearning.Receiver.Grain.Field.single_radiates

