import ReceiverSkyRadial

/-!
# The exact loss of binary discrimination under two independent sky uncertainties
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver
open Family

def guaranteed (A B : ℂ) (r s : ℝ) :=
  (1+Real.sin (response * max 0 (‖B-A‖-(r+s))))/2

theorem uncertain_value (A B : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Family.value (gaps (uncertainSky A r) (uncertainSky B s)) ⊥ = guaranteed A B r s := by
  rw [Family.value,disk_gap A B hr hs,static_least _ (add_nonneg hr hs)]
  rfl

theorem uncertain_odds (A B : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : response * (‖B-A‖+(r+s)) ≤ π/2) (p : ℝ) :
    ((∃ R, familyGuarantee (uncertainSky A r) (uncertainSky B s) ⊥ R p) ↔
      p ≤ guaranteed A B r s) ∧
    ((∃ (u : Times → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
        familyGuarantee (uncertainSky A r) (uncertainSky B s) ⊥ (tide_reading hu M) p) ↔
      p ≤ guaranteed A B r s) := by
  have hc := gaps_convex (disk_convex A r) (disk_convex B s)
  have he : Family.Small (gaps (uncertainSky A r) (uncertainSky B s)) ⊥ := by
    rw [disk_gap A B hr hs]
    exact static_envelope _ _ h
  rw [← uncertain_value A B hr hs]
  exact family_equality (sky_nonempty A hr) (sky_nonempty B hs) hc he p

theorem indistinct_skies (A B : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∃ x, x ∈ uncertainSky A r ∧ x ∈ uncertainSky B s) ↔ ‖B-A‖ ≤ r+s := by
  constructor
  · rintro ⟨x,hx,hy⟩
    have hz : 0 ∈ gaps (uncertainSky A r) (uncertainSky B s) :=
      ⟨x,hx,x,hy,sub_self _⟩
    rw [disk_gap A B hr hs] at hz
    obtain ⟨u,hu,he⟩ := hz
    have h0 : u = 0 := by
      have h₁ := sky_intensity u
      rw [he,norm_zero] at h₁
      exact norm_eq_zero.mp ((mul_eq_zero.mp h₁.symm).resolve_left response_positive.ne')
    simpa only [Metric.mem_closedBall,h0,dist_zero_left] using hu
  · intro h
    have hz : 0 ∈ gaps (uncertainSky A r) (uncertainSky B s) := by
      rw [disk_gap A B hr hs]
      exact ⟨0,by simpa only [Metric.mem_closedBall,dist_zero_left] using h,map_zero _⟩
    obtain ⟨a,ha,b,hb,hab⟩ := hz
    exact ⟨a,ha,(sub_eq_zero.mp hab) ▸ hb⟩

/-- The exact coincidence obstruction has no small-angle hypothesis. -/
theorem confusion (A B : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : ‖B-A‖ ≤ r+s) (N : Submodule ℝ (Tape Times)) (R : Sensor (Tape Times) Bool)
    {p : ℝ} (hp : familyGuarantee (uncertainSky A r) (uncertainSky B s) N R p) :
    p ≤ 1/2 := by
  obtain ⟨x,h₁,h₂⟩ := (indistinct_skies A B hr hs).mpr h
  have hh := hp x h₁ x h₂ 0 N.zero_mem
  have hn := (R.normalized (x+0)).2
  rw [Fintype.sum_bool] at hn
  linarith only [hh,hn]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.uncertain_value
#print axioms QuantumLearning.Receiver.Decision.Sky.uncertain_odds
#print axioms QuantumLearning.Receiver.Decision.Sky.indistinct_skies
#print axioms QuantumLearning.Receiver.Decision.Sky.confusion
