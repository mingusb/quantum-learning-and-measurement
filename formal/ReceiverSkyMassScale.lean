import ReceiverSkyMassHistory

/-!
# A conditional scale per solar mass and for one explicitly specified supply history
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

/-- Kilograms used for the numerical solar mass conversion. -/
def solarKg : ℝ := 198847 * 10^25

/-- Nominal duration of the received history in Julian years. The
choice of age and the steady state interpretation are external inputs. -/
def durationYears : ℝ := 4540000000 - flight/31557600

/-- This range is an adopted flow scenario in solar masses per year. -/
def Supply (q : ℝ) := q ∈ Icc (52/10^10:ℝ) (95/10^10)

/-- Milligrams of newly delivered material per nominal solar mass
of original material captured in the specified collision model. -/
theorem per_sun {ι : Type} (s : Finset ι) (c : ι → Cohort)
    (h : (∑ i ∈ s, (c i).delivered) = solarKg) :
    25.69 < 10^6 * (∑ i ∈ s, (c i).gross) ∧
    10^6 * (∑ i ∈ s, (c i).gross) < 192.25 := by
  obtain ⟨a,b,_⟩ := history_mass s c
  rw [h,solarKg] at a b
  constructor <;> linarith only [a,b]

/-- An all-flow scenario over a nominal 4.54 billion years, counting the
part already propagated. Only completed trials are assigned to the supply.
No observational conclusion about the history is assumed. -/
theorem lifetime_grams {ι : Type} (s : Finset ι) (c : ι → Cohort)
    {q : ℝ} (hq : Supply q)
    (h : (∑ i ∈ s, (c i).delivered) = q * durationYears * solarKg) :
    let added := 1000 * ∑ i ∈ s, (c i).gross
    let signed := 1000 * ∑ i ∈ s, (c i).net
    0.6065 < added ∧ added < 8.292 ∧
    116/10^37 < signed ∧ signed < 132/10^35 := by
  obtain ⟨a,b,d,e⟩ := history_mass s c
  have h₁ : 4539973257 < durationYears := by
    unfold durationYears
    linarith only [flight_years.2]
  have h₂ : durationYears < 4539973258 := by
    unfold durationYears
    linarith only [flight_years.1]
  have L := mul_le_mul hq.1 h₁.le (by norm_num) (by linarith only [hq.1])
  have U := mul_le_mul hq.2 h₂.le (by linarith only [h₁]) (by norm_num)
  rw [h,solarKg] at a b d e
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [a,L]
  · linarith only [b,U]
  · linarith only [d,L]
  · linarith only [e,U]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.per_sun
#print axioms QuantumLearning.Receiver.Decision.Sky.lifetime_grams
