import ReceiverSkyTwoLimits

/-!
# The complete static two-disk comparison at all separations
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver Metric

theorem static_range (A B : ℂ) :
    rangeOf (skyAction A) (skyAction B) ⊥ = response * ‖B-A‖ := by
  rw [rangeOf,Submodule.bot_coe,infDist_singleton,dist_zero_right,← map_sub,sky_intensity]

theorem static_span (A B : ℂ) {r q : ℝ} (hr : q/2*‖B-A‖ = r) :
    spansErrors (uncertainSky A r) (uncertainSky B r) (skyAction A) (skyAction B) q := by
  intro f hf
  have h : ‖f • (B-A)‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,← hr]
    exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)
  constructor
  · refine ⟨A+f • (B-A),?_,by rw [map_add,map_smul,map_sub]⟩
    rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  · refine ⟨B-f • (B-A),?_,by rw [map_sub,map_smul,map_sub]⟩
    rwa [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]

theorem static_support (A B : ℂ) {r q : ℝ} (hr : q/2*‖B-A‖ = r) :
    supported (uncertainSky A r) (uncertainSky B r) (skyAction A) (skyAction B) ⊥ q := by
  obtain ⟨L,hl,he⟩ := phase_max (skyAction B-skyAction A) ⊥
  have bound (z : ℂ) (x : Tape Times) (hx : x ∈ uncertainSky z r) :
      |L.eval (x-skyAction z)| ≤ q/2*rangeOf (skyAction A) (skyAction B) ⊥ := by
    obtain ⟨w,hw,rfl⟩ := hx
    refine (L.bound _).trans ?_
    rw [← map_sub,sky_intensity,static_range,mul_left_comm,hr]
    rw [mem_closedBall,dist_eq_norm] at hw
    exact mul_le_mul_of_nonneg_left hw response_positive.le
  exact ⟨L,hl,he,bound A,bound B⟩

theorem static_receivers (A B : ℂ) {r q : ℝ} (hq : 0 ≤ q) (ho : q ≤ 1)
    (hr : q/2*‖B-A‖ = r) (p : ℝ) :
    ((∃ R, familyGuarantee (uncertainSky A r) (uncertainSky B r) ⊥ R p) ↔
      p ≤ win (clip (response * (‖B-A‖-2*r)))) ∧
    ((∃ (u : Times → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
        familyGuarantee (uncertainSky A r) (uncertainSky B r) ⊥ (tide_reading hu M) p) ↔
      p ≤ win ((1-q)*clip (response*‖B-A‖))) := by
  have h := two_receivers hq ho (static_span A B hr) (static_support A B hr) p
  rwa [static_range,show (1-q)*(response*‖B-A‖) = response*(‖B-A‖-2*r)
    by rw [← hr];ring] at h

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.static_range
#print axioms QuantumLearning.Receiver.Decision.Sky.static_span
#print axioms QuantumLearning.Receiver.Decision.Sky.static_support
#print axioms QuantumLearning.Receiver.Decision.Sky.static_receivers
