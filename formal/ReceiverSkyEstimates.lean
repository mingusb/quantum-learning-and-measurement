import ReceiverSkySections
import ReceiverSkyTwinIntegral
import ReceiverSkyReversal

/-!
# Numerical error of the exclusive contact area estimate
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory QuantumLearning.Tidal.Flow

theorem unique_bound {p q : Uniform.Run} (ht : q.T = p.T) (hf : ∀ t, q.E t = -p.E t)
    {r : ℝ} (hr : 0 < r) :
    |uniqueShare p q r - p.magnitude/π| ≤ 7*p.ξ^2 := by
  rw [twin_probability p q hr]
  have he (x : ℝ) : x/(8*π)-p.magnitude/π = (x-8*p.magnitude)/(8*π) := by
    have hp := Real.pi_pos
    field_simp
  rw [he,abs_div,abs_of_pos (show 0 < 8*π by positivity),div_le_iff₀ (by positivity)]
  linarith only [twin_integral ht hf]

def exclusiveRate (last p r : ℝ) :=
  uniqueShare (Uniform.experiment last p) (Uniform.experiment last (p+π/2)) r

lemma twin_numbers {m ξ w : ℝ} (hx : 0 ≤ ξ) (hu : ξ ≤ 3037/10^37)
    (hs : 32308/10^40 < m/(2*π) ∧ m/(2*π) < 24168/10^39)
    (h : |w - m/π| ≤ 7*ξ^2) :
    64615/10^40 < w ∧ w < 48337/10^39 := by
  have he : m/π = 2 * (m / (2*π)) := by
    have hp := Real.pi_pos
    field_simp
  rw [he,abs_le] at h
  have ht := pow_le_pow_left₀ hx hu 2
  constructor <;> linarith only [ht,hs.1,hs.2,h.1,h.2]

lemma numbers_at {P Q : Uniform.Run} (ht : Q.T = P.T) (hf : ∀ t, Q.E t = -P.E t)
    (hu : P.ξ ≤ 3037/10^37)
    (hs : 32308/10^40 < P.magnitude/(2*π) ∧ P.magnitude/(2*π) < 24168/10^39)
    {r : ℝ} (hr : 0 < r) :
    64615/10^40 < uniqueShare P Q r ∧ uniqueShare P Q r < 48337/10^39 :=
  @twin_numbers P.magnitude P.ξ (uniqueShare P Q r) P.nonneg hu hs (unique_bound ht hf hr)

lemma twin_same {P Q : Uniform.Run} {r : ℝ}
    (h : Grain.fraction r (Q.meets r) = Grain.fraction r (P.meets r)) :
    uniqueShare Q P r = uniqueShare P Q r := by
  rw [uniqueShare,uniqueShare,fraction_inter (Q.meets_meas r) (P.meets_meas r) (Q.enclosed _),
    fraction_inter (P.meets_meas r) (Q.meets_meas r) (P.enclosed _),h,Set.inter_comm]
end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.unique_bound
#print axioms QuantumLearning.Receiver.Decision.Sky.twin_numbers
#print axioms QuantumLearning.Receiver.Decision.Sky.numbers_at
#print axioms QuantumLearning.Receiver.Decision.Sky.twin_same
