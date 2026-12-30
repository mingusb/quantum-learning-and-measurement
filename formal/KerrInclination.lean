import KerrGeneralCapture

/-!
# Admissibility of the initial polar data in angular coordinates
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000


theorem inclination {a e l q θ h : ℝ}
    (ax : Real.sin θ = 0 → l = 0)
    (k : q = h^2 + Real.cos θ^2 * (a^2*(1-e^2) + (l / Real.sin θ)^2)) :
    Data a e l q (Real.cos θ) (-Real.sin θ * h) := by
  refine ⟨Real.cos_sq_le_one _,?_,?_⟩
  · rw [k,flattening]
    nlinarith only [sq_nonneg h,mul_nonneg (sq_nonneg (Real.cos θ)) (sq_nonneg (l/Real.sin θ))]
  · have sf : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      linarith only [Real.sin_sq_add_cos_sq θ]
    rw [polar,k,flattening,sf]
    by_cases s : Real.sin θ = 0
    · simp [s,ax s]
    · field_simp
      ring

end QuantumLearning.Tidal.Flow.Infall

#print axioms QuantumLearning.Tidal.Flow.Infall.inclination

