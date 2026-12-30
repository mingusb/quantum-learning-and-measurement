import ReceiverDecisionCircleFloor

/-!
# A lower bound independent of the unknown phase and the two offsets
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open QuantumLearning.Receiver.Grain

def fraction : ℝ := 36122/1000000
def secured : ℝ := 50001/10^73

theorem fraction_bounds : fraction ∈ Icc (0:ℝ) 1 := by norm_num [fraction]

theorem power_all (a : ℝ) :
    2*secured ≤ fraction*power major (Real.sin a) +
      (1-fraction)*power minor (Real.cos a) := by
  obtain ⟨hx,hy,hp,hq⟩ := axis_limits
  have h := power_floor (by norm_num) hx (hy.trans (by norm_num)) (Real.abs_sin_le_one a)
  have k := power_floor (by norm_num) hp (hq.trans (by norm_num)) (Real.abs_cos_le_one a)
  have h1 := mul_le_mul_of_nonneg_left h fraction_bounds.1
  have h2 := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr fraction_bounds.2)
  unfold fraction almost at h1 h2
  unfold secured fraction
  linarith only [h1,h2,Real.sin_sq_add_cos_sq a,sq_nonneg (Real.cos a),sq_nonneg (Real.sin a)]

def blind {u : ℂ} (hu : ‖u‖ ≤ 1) :=
  lottery fraction_bounds (flip (norm_one (α:=ℂ)).le) (flip hu)

theorem blind_lab {u : ℂ} (hu : ‖u‖ ≤ 1) : Lab (blind hu) :=
  .choose fraction_bounds (.fixed (prescribed _ dark)) (.fixed (prescribed _ dark))

theorem blind_dark {u : ℂ} (hu : ‖u‖ ≤ 1) {x : Tape Times} (hx : x ∈ constantSky) :
    (blind hu).law x true = 0 := by
  simp only [blind,lottery,combine,flip_dark _ hx,mul_zero,add_zero]

theorem blind_success {u : ℂ} (hu : ‖u‖ ≤ 1) (he : u^2 = Complex.I) :
    secureCircle (blind hu) secured := by
  intro a x hx
  have hz := ((blind hu).normalized x).2
  rw [Fintype.sum_bool,blind_dark hu hx,zero_add] at hz
  rw [average_success,hz]
  simp only [blind,lottery,combine,major_power hx,minor_power hu he hx]
  linarith only [power_all a]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.fraction_bounds
#print axioms QuantumLearning.Receiver.Decision.power_all
#print axioms QuantumLearning.Receiver.Decision.blind_lab
#print axioms QuantumLearning.Receiver.Decision.blind_dark
#print axioms QuantumLearning.Receiver.Decision.blind_success

