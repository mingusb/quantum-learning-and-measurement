import KerrTimelike

/-!
# The second fragment is an equatorial reflection of the first
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open MeasureTheory

theorem reflection (b : ℝ) :
    (daughter (-b)).e = (daughter b).e ∧ (daughter (-b)).l = (daughter b).l ∧
    inclination (daughter (-b)) = -inclination (daughter b) ∧
    carter (daughter (-b)) = carter (daughter b) := by
  simp [inclination,carter,daughter,times,pushed,boost_neg]

theorem reflect_radial (b : ℝ) :
    factor (daughter (-b)) = factor (daughter b) ∧
    minoRate (daughter (-b)) = minoRate (daughter b) := by
  obtain ⟨e,l,_,q⟩ := reflection b
  have h : factor (daughter (-b)) = factor (daughter b) := by
    ext x
    unfold factor
    rw [e,l,q]
  exact ⟨h,by ext x; rw [minoRate,minoRate,h]⟩

theorem reflect_latitude (b x : ℝ) :
    latitude (daughter (-b)) x = -latitude (daughter b) x := by
  obtain ⟨e,_,j,_⟩ := reflection b
  have hp : polarRate (daughter (-b)) = polarRate (daughter b) := by
    ext y
    simp [polarRate,latitudeSq,flatten,e,j]
  unfold latitude latPhase mino
  rw [j,hp,(reflect_radial b).2,neg_mul]

theorem reflect_clock (b : ℝ) :
    properRate (daughter (-b)) = properRate (daughter b) := by
  ext x
  simp [properRate,sigma,reflect_latitude,(reflect_radial b).2]

theorem same_curve (b : ℝ) :
    plungeR (daughter (-b)) = plungeR (daughter b) ∧
    proper (daughter (-b)) atH = proper (daughter b) atH ∧
    ∀ t, plungeAngle (daughter (-b)) t = -plungeAngle (daughter b) t := by
  refine ⟨?_,?_,?_⟩
  · ext t
    simp only [plungeR,distanceAt,reflect_clock]
  · simp only [proper,reflect_clock]
  · intro t
    simp only [plungeAngle,distanceAt,reflect_latitude,reflect_clock]

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.reflection
#print axioms QuantumLearning.Tidal.Flow.reflect_radial
#print axioms QuantumLearning.Tidal.Flow.reflect_latitude
#print axioms QuantumLearning.Tidal.Flow.reflect_clock
#print axioms QuantumLearning.Tidal.Flow.same_curve

