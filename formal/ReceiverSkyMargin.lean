import ReceiverSkyWrapped

/-!
# A universal sensor bound and the linear phase bound at arbitrary strength
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B : Set E} {a b : E} {q p : ℝ}

def rangeOf (a b : E) (N : Submodule ℝ E) := infDist (b-a) (N : Set E)
def win (x : ℝ) := (1+Real.sin x)/2

theorem radial_upper (hq : 0 ≤ q) (ho : q ≤ 1)
    (he : spansErrors A B a b q) (N : Submodule ℝ E)
    (R : Sensor E Bool) (hp : familyGuarantee A B N R p) :
    p ≤ win (clip ((1-q)*rangeOf a b N)) := by
  let x := a + (q/2) • (b-a)
  let y := b - (q/2) • (b-a)
  obtain ⟨hl,hr⟩ := he (q/2) (by rw [abs_of_nonneg (by positivity)])
  have hh : p ≤ odds (y-x) N := by
    apply success_bound (anchored R x)
    intro t ht
    change p ≤ (R.law (x+t) false + R.law (x+(t+(y-x))) true)/2
    rw [show x+(t+(y-x)) = y+t by abel]
    exact hp _ hl _ hr t ht
  have h : y-x = (1-q) • (b-a) := by
    unfold x y
    module
  rw [odds,separation,h,← quotient_distance,map_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ho),quotient_distance] at hh
  exact hh

theorem linear_upper (hq : 0 ≤ q) (ho : q ≤ 1)
    (he : spansErrors A B a b q) (N : Submodule ℝ E)
    (L : Phase E) (M : Readout Bool) (hp : familyGuarantee A B N (coherent L M) p) :
    p ≤ win ((1-q)*clip (rangeOf a b N)) := by
  rcases le_total (rangeOf a b N) (π/2) with h|h
  · have hh : (1-q)*rangeOf a b N ≤ π/2 :=
      (mul_le_of_le_one_left infDist_nonneg (by linarith)).trans h
    have hr := radial_upper hq ho he N _ hp
    rw [clip,min_eq_left hh] at hr
    rwa [clip,min_eq_left h]
  · rw [clip,min_eq_right h]
    exact periodic_ceiling hq ho he N L M hp

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.radial_upper
#print axioms QuantumLearning.Receiver.Decision.Sky.linear_upper
