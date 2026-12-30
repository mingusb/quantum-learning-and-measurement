import KerrTurningRoot

/-!
# Analytic phase representation of polar motion in Mino time
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000


def track (A B C : ℝ) := pace (Real.sqrt C) (Real.sqrt (C-A*B))
def ordinate (B u : ℝ) := Real.sqrt B * Real.sin u
def tilt (A B C u : ℝ) := Real.sqrt B * (Real.cos u * track A B C u)
variable {A B C l q x T : ℝ}

theorem track_square (h : 0 ≤ C) (b : 0 ≤ C-A*B) (u : ℝ) :
    track A B C u ^ 2 = C-A*B*Real.sin u^2 := by
  rw [track,pace_square, Real.sq_sqrt h,Real.sq_sqrt b,Real.cos_sq']
  ring

theorem ordinate_square (h : 0 ≤ B) (u : ℝ) :
    ordinate B u ^ 2 = B * Real.sin u ^ 2 := by
  rw [ordinate,mul_pow,Real.sq_sqrt h]

theorem polar_rate (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ C-A*B)
    (hf : ∀ u, polar A l q u = (B-u)*(C-A*u)) (u : ℝ) :
    tilt A B C u ^ 2 = polar A l q (ordinate B u ^ 2) := by
  rw [hf, ordinate_square hb,tilt,mul_pow,Real.sq_sqrt hb,mul_pow,track_square hc hd,Real.cos_sq']
  ring

theorem reach_value (hb : 0 < B) (hx : x^2 ≤ B) : ∃ u, ordinate B u = x := by
  have h := Real.sqrt_pos.mpr hb
  have b := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_sq_eq_abs,abs_le] at b
  refine ⟨Real.arcsin (x / Real.sqrt B),?_⟩
  rw [ordinate,Real.sin_arcsin ((le_div_iff₀ h).mpr (by simpa using b.1))
    ((div_le_iff₀ h).mpr (by simpa using b.2)),mul_div_cancel₀ _ h.ne']

structure PolarArc (A l q T x w : ℝ) (z v : ℝ → ℝ) : Prop where
  position : z 0 = x
  velocity : v 0 = w
  extent : ∀ t ∈ Ioo (-T) T, z t ^ 2 ≤ 1
  deriv : ∀ t ∈ Ioo (-T) T, HasDerivAt z (v t) t
  carter : ∀ t ∈ Ioo (-T) T, v t ^ 2 = polar A l q (z t ^ 2)

theorem polar_path (hb : B ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ C) (hd : 0 ≤ C-A*B)
    (hf : ∀ u, polar A l q u = (B-u)*(C-A*u)) (ht : 0 < T) (u : ℝ) :
    ∃ z v, PolarArc A l q T (ordinate B u) (tilt A B C u) z v := by
  obtain ⟨f,g,p⟩ := phase_solution (Real.sqrt C) (Real.sqrt (C-A*B)) u ht
  refine ⟨fun t => ordinate B (f t), fun t => tilt A B C (f t),
    ⟨by simp [g], by simp [g],?_,?_,?_⟩⟩
  · intro t _
    rw [ordinate_square hb.1.le]
    exact (mul_le_of_le_one_right hb.1.le (Real.sin_sq_le_one _)).trans hb.2
  · intro t h
    exact ((p t h).sin).const_mul _
  · exact fun t _ => polar_rate hb.1.le hc hd hf (f t)

end QuantumLearning.Tidal.Flow.Infall

#print axioms QuantumLearning.Tidal.Flow.Infall.track_square
#print axioms QuantumLearning.Tidal.Flow.Infall.ordinate_square
#print axioms QuantumLearning.Tidal.Flow.Infall.polar_rate
#print axioms QuantumLearning.Tidal.Flow.Infall.reach_value
#print axioms QuantumLearning.Tidal.Flow.Infall.polar_path

