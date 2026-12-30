import DustFieldSnapshot

/-!
# The second and fourth coefficients of the independent series calculation
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


def c2 (z v a : ℂ) := z * (a/2) + v*v + (a/2)*z
def c4 (z v a j s : ℂ) := z*(s/24) + v*(j/6) + (a/2)*(a/2) + (j/6)*v + (s/24)*z

theorem convolution (x : Track) (t : ℝ) (m : ℂ) :
    2*m*c2 (x.z t) (x.v t) (x.a t) = strain m x t ∧
    12*m*c4 (x.z t) (x.v t) (x.a t) (x.j t) (x.s t) = field m x t := by
  unfold c2 c4 strain field
  constructor <;> ring

def series1 (q g f : ℝ) := -3/2*(2*g)*f/q
def series2 (q g k f : ℝ) :=
  ((-5/2)*(2*g)*series1 q g f + (-3)*k*f)/(2*q)

theorem binomial (q g k : ℝ) (hp : 0 < q) :
    series1 q g (1/(Real.sqrt q)^3) = -3*g/(Real.sqrt q)^5 ∧
    series2 q g k (1/(Real.sqrt q)^3) =
      (15*g^2/(Real.sqrt q)^7 - 3*k/(Real.sqrt q)^5)/2 := by
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  unfold series2 series1
  constructor
  · field_simp
    rw [he]
  · field_simp
    rw [show (Real.sqrt q)^4 = q^2 by rw [show 4 = 2*2 by decide,pow_mul,he],he]
    ring

theorem force_coefficients (m r u a f f₁ f₂ : ℝ) :
    m*r*f/2 = m*(r*f)/2 ∧
    m*((r*f₁ + u*f)/6) = m*(u*f + r*f₁)/6 ∧
    m*(r*(f₂/2)+u*f₁+(a/2)*f)/12 = m*(a*f+2*u*f₁+r*f₂)/24 := by
  refine ⟨?_,?_,?_⟩ <;> ring

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.convolution
#print axioms QuantumLearning.Receiver.Grain.Field.binomial
#print axioms QuantumLearning.Receiver.Grain.Field.force_coefficients

