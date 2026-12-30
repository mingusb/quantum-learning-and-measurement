import KerrMino

/-!
# A bound on the Mino interval, uniform over the entire chart
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open MeasureTheory

theorem bound_sqrt {x : ℝ} (h : x ∈ chart) :
    0 < 1.8 / Real.sqrt (radius x) ∧ 1.8 / Real.sqrt (radius x) < 1.5 := by
  have hr := radius_pos h
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr hr)]
  nlinarith [Real.sq_sqrt hr.le,Real.sqrt_pos.mpr hr,(chart_bounds h).1]

variable {u : Momentum} {x : ℝ}

theorem mino_duration (p : Drop u) (h : x ∈ chart) : |mino u x| < 1.5 := by
  have a := mino_reg p
  have hu := rate_comparison chart_domain a.cont
    (fun _ ht => upper_primitive ht) (fun _ ht => mino_max p ht)
  have hb := bound_sqrt h
  have h₀ := bound_sqrt chart_domain.zero
  have hl := (primitive_strict a).monotoneOn
  unfold mino
  have he := prim_zero (minoRate u)
  rw [abs_lt]
  rcases le_total 0 x with hx | hx
  · have t := hu a.zero h hx
    have s := hl a.zero h hx
    constructor <;> linarith [h₀.1,hb.2]
  · have t := hu h a.zero hx
    have s := hl h a.zero hx
    constructor <;> linarith [h₀.2,hb.1]

theorem mino_rate (p : Drop u) (h : x ∈ chart) :
    HasDerivAt (mino u) (minoRate u x) x :=
  primitive_rate chart_domain (mino_reg p).cont h

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.bound_sqrt
#print axioms QuantumLearning.Tidal.Flow.mino_duration
#print axioms QuantumLearning.Tidal.Flow.mino_rate

