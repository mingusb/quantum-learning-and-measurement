import DustSight

/-!
# A circular Sun and Earth–Moon barycentre with the specified distance and sky direction
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

/-- Gravitational parameters in cubic metres per second squared.
The inclination uses the J2000 ecliptic with the IAU 1976 obliquity. -/
def solarGM : ℝ := 132712440041279419000
def emGM : ℝ := (398600.435507+4902.800118)*10^9
def au : ℝ := 149597870700
def light : ℝ := 299792458
def distance : ℝ := 253*10^18
def flight : ℝ := distance/light
def rate : ℝ := Real.sqrt ((solarGM+emGM)/au^3)
def coupling : ℝ := (solarGM*emGM/(solarGM+emGM))/(light^4*distance)

def solar (epoch phase : ℝ) : Orbit :=
  ⟨au,rate,aspect,phase,epoch,flight,coupling⟩

theorem flight_years : 26742 < flight/31557600 ∧ flight/31557600 < 26743 := by
  norm_num [flight,distance,light]

theorem kepler : rate^2 * au^3 = solarGM+emGM := by
  unfold rate
  rw [Real.sq_sqrt (by norm_num [solarGM,emGM,au])]
  exact div_mul_cancel₀ _ (by norm_num [au])

theorem rate_bound : |rate| ≤ 21/10^8 := by
  rw [rate,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  norm_num [solarGM,emGM,au]

theorem solar_strength (epoch phase : ℝ) :
    2777/10^47 < (solar epoch phase).strength ∧
    (solar epoch phase).strength < 2778/10^47 := by
  have he : rate^4 = ((solarGM+emGM)/au^3)^2 := by
    rw [show 4 = 2*2 by decide,pow_mul,rate,Real.sq_sqrt (by norm_num [solarGM,emGM,au])]
  change 2777/10^47 < 4*coupling*au^2*rate^4 ∧ 4*coupling*au^2*rate^4 < 2778/10^47
  rw [he]
  norm_num [coupling,solarGM,emGM,au,light,distance]

theorem in_band (epoch phase : ℝ) : (solar epoch phase).Band := by
  obtain ⟨hl,hu⟩ := solar_strength epoch phase
  refine ⟨?_,?_,source_aspect.1,source_aspect.2,rate_bound⟩ <;>
    rw [abs_of_pos (show 0 < (solar epoch phase).strength by linarith)] <;> linarith

theorem live (epoch phase : ℝ) : (solar epoch phase).Active := by
  refine ⟨show au ≠ 0 by norm_num [au],show rate ≠ 0 from ?_,
    show coupling ≠ 0 by norm_num [coupling,solarGM,emGM,light,distance],
    show aspect ≠ 0 from ?_⟩
  · exact (Real.sqrt_pos.mpr (by norm_num [solarGM,emGM,au])).ne'
  · exact abs_pos.mp (lt_of_lt_of_le (by norm_num) source_aspect.1)

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.flight_years
#print axioms QuantumLearning.Receiver.Grain.kepler
#print axioms QuantumLearning.Receiver.Grain.rate_bound
#print axioms QuantumLearning.Receiver.Grain.solar_strength
#print axioms QuantumLearning.Receiver.Grain.in_band
#print axioms QuantumLearning.Receiver.Grain.live

