import UnitaryGram
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Local unitary sensor and centered estimator data

The derivative of each estimate is taken by varying the sensor only.
All reported values stay fixed. Each entry of G is an actual derivative
of the corresponding finite expectation.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix
open scoped Matrix.Norms.L2Operator

variable {p r : ℕ} {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω]

structure Sensor (f : (Fin p → ℝ) → Matrix n n ℂ)
    (A : Option (Fin p) → Matrix n n ℂ) : Prop where
  nominal : f 0 = A none
  unitary : ∀ θ, (f θ)ᴴ * f θ = 1
  diff : ∀ i, HasDerivAt (fun t : ℝ => f (Pi.single i t)) (A (some i)) 0

structure Estimates (P : (Fin p → ℝ) → Ω → ℝ) (Y : Fin r → Ω → ℝ)
    (G : Matrix (Fin r) (Fin p) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) : Prop where
  centered : ∀ a, ∑ y, P 0 y * Y a y = 0
  covariance : ∀ a b, ∑ y, P 0 y * Y a y * Y b y = V a b
  response : ∀ a i, HasDerivAt (fun t : ℝ => ∑ y, P (Pi.single i t) y * Y a y) (G a i) 0

theorem Sensor.nominal_unitary {f : (Fin p → ℝ) → Matrix n n ℂ}
    {A : Option (Fin p) → Matrix n n ℂ} (h : Sensor f A) : (A none)ᴴ * A none = 1 := by
  rw [← h.nominal, h.unitary]

#print axioms Sensor.nominal_unitary
end Phase.UnitaryMemory
