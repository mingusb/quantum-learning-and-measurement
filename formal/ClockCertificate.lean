import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact row test for the probability of reaching prescribed time bins

Integer state i from 0 to 30 represents discrepancy i − 15.
The transition weights below are Poisson(32) probabilities with the
common denominator 62! exp(32) removed. Using 27183 / 10000 as an
upper bound for exp(1) gives the displayed integer inequalities.
-/

namespace QuantumLearning.ClockCertificate
open Finset

def weight (i : ℕ) : ℕ := (i+1)*(31-i)
def scale (n : ℕ) : ℕ := Nat.factorial 62 / Nat.factorial n
def row (i : ℕ) : ℕ :=
  ∑ j ∈ range 31, scale (32+j-i) * 32^(32+j-i) * weight j

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem row_bound : ∀ i : Fin 31,
    20 * 10000^32 * row i.val ≥
    17 * 27183^32 * Nat.factorial 62 * weight i.val := by
  decide +kernel

#print axioms row_bound
end QuantumLearning.ClockCertificate
