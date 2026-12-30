import LearnBridgeInstrumentNorm

/-!
# Averaging the independent sign removes every even order
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}
variable {u v : ℕ → Op E} {D D' : Op E}

theorem powers_mul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (L M : A) (c : ℂ) {i n : ℕ} (hi : i ≤ n) :
    (c^i • L) * (c^(n-i) • M) = c^n • (L * M) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Nat.add_sub_of_le hi]

theorem reflected_sandwich (u v : ℕ → Op E) (n : ℕ) :
    sandwich (reflected u) (reflected v) n = (-1:ℂ)^n • sandwich u v n := by
  rw [sandwich, sandwich, convolve, convolve, Finset.smul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [adj, reflected, map_smulₛₗ, map_pow, map_neg, map_one]
  exact powers_mul (A := Action E) (left (adj u i)) (right (v (n-i))) (-1) (Nat.lt_succ_iff.mp (mem_range.mp hi))

theorem even_instrument (s : Bool) (u : ℕ → Op E) (hn : Even n) :
    instrument s (reflected u) n = instrument s u n := by
  simp only [instrument, mean, phase, quadrature]
  rw [reflected_sandwich, reflected_sandwich (reflected u) u, reflected_sandwich u (reflected u)]
  simp [hn.neg_one_pow]

theorem selected_even (s : Bool) (u : ℕ → Op E) (hn : Even n) :
    selected s u n = 0 := by
  simp [selected, mean, phase, even_instrument s u hn]

#print axioms selected_even

end QuantumLearning.Control.Probe
