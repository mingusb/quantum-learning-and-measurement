import OrderSix
import Mathlib.Tactic.FinCases

/-!
# Operators on the two-dimensional Choi support
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

abbrev Wire := Fin 3 → ℂ
def phase (z : ℂ) : Wire := ![1,z,conj z]

def pick (k : Fin 3) : Wire := fun j => if j = k then 1 else 0
def offset (k : Fin 3) : ℂ := if k = 0 then 1 else 0

/-- Code of the matrix entry multiplying the effect at (i,j). -/
def code (i j : Fin 2) : Fin 3 :=
  if i = j then 0 else if i = 0 then 1 else 2

def qubit (z : ℂ) := (!![1,conj z; z,1] : Matrix (Fin 2) (Fin 2) ℂ)

theorem on_support (z : ℂ) (i j : Fin 2) : phase z (code i j) = qubit z j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem wire_zero : pick 0 = phase 0 := by
  funext i
  fin_cases i <;> simp [pick,phase]

theorem wire_one :
    pick 1 = (1/2 : ℂ) • (phase 1 + (-Complex.I) • phase Complex.I +
      (Complex.I - 1) • phase 0) := by
  funext i
  fin_cases i <;> simp [pick,phase] <;> ring

theorem wire_two :
    pick 2 = (1/2 : ℂ) • (phase 1 + Complex.I • phase Complex.I +
      (-Complex.I - 1) • phase 0) := by
  funext i
  fin_cases i <;> simp [pick,phase] <;> ring

/-- Three actual processes suffice to extract each coefficient. -/
theorem coefficient (f : Wire →ₗ[ℂ] ℂ) (z : ℂ)
    (h : ∀ t : ℂ, ‖t‖ ≤ 1 → f (phase t) = z) (k : Fin 3) :
    f (pick k) = offset k * z := by
  have h₀ := h 0 (by simp)
  have h₁ := h 1 (by simp)
  have hi := h Complex.I (by simp)
  fin_cases k <;> simp [wire_zero,wire_one,wire_two, h₀,h₁,hi,offset] <;> ring

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.on_support
#print axioms Phase.ThreeCalls.wire_zero
#print axioms Phase.ThreeCalls.wire_one
#print axioms Phase.ThreeCalls.wire_two
#print axioms Phase.ThreeCalls.coefficient

