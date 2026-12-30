import ReceiverSkyUncertainOdds
import ReceiverSkyVirgo

/-!
# Which missing masses can exactly imitate a given contrast?
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver Metric

def skyWithUnknown {ι : Type} (C : ℂ) (s : Finset ι) (m d : ι → ℝ) : Set (Tape Times) :=
  {t | ∃ c ∈ directions s m d, skyAction (C+c) = t}

theorem unknown_eq {ι : Type} (C : ℂ) (s : Finset ι) (m d : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hd : ∀ i ∈ s, 0 < d i) :
    skyWithUnknown C s m d = uncertainSky C (skyRadius s m d) := by
  ext t
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨C+c,by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
      using (possible_disk s m d hm hd c).mp hc,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x-C,(possible_disk s m d hm hd _).mpr
      (by simpa only [mem_closedBall,dist_eq_norm] using hx),by rw [add_sub_cancel]⟩

theorem unknown_indistinct {ι : Type} (A B : ℂ) (s : Finset ι) (m d : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hd : ∀ i ∈ s, 0 < d i) :
    (∃ t, t ∈ skyWithUnknown A s m d ∧ t ∈ skyWithUnknown B s m d) ↔
      ‖B-A‖ ≤ 2 * skyRadius s m d := by
  rw [unknown_eq A s m d hm hd,unknown_eq B s m d hm hd,two_mul]
  exact indistinct_skies A B (radius_nonneg s m d hm hd) (radius_nonneg s m d hm hd)

/-- The two alternative directions belong to different candidate skies. -/
def withBody (A : ℂ) (m d : ℝ) :=
  skyWithUnknown A ({()} : Finset Unit) (fun _ => m) (fun _ => d)

theorem body_indistinct (A B : ℂ) {m d : ℝ} (hm : 0 ≤ m) (hd : 0 < d) :
    (∃ t, t ∈ withBody A m d ∧ t ∈ withBody B m d) ↔
      ‖B-A‖ * d^3 ≤ 3 * gmSun * m := by
  unfold withBody
  rw [unknown_indistinct A B _ _ _ (fun _ _ => hm) (fun _ _ => hd)]
  simp only [skyRadius,Finset.sum_singleton,favorable,strength]
  have e : (2:ℝ) * (3/2 * (gmSun*m / d^3)) = 3 * gmSun * m / d^3 := by ring
  rw [e,le_div_iff₀ (by positivity : 0 < d^3)]

theorem same_direction_no_change (A B z : ℂ) (m d : ℝ) :
    (B + source m d z) - (A + source m d z) = B-A := by abel

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.unknown_eq
#print axioms QuantumLearning.Receiver.Decision.Sky.unknown_indistinct
#print axioms QuantumLearning.Receiver.Decision.Sky.body_indistinct
#print axioms QuantumLearning.Receiver.Decision.Sky.same_direction_no_change
