import LearnBridgeFiniteBits

/-!
# Inverse estimates from finite one-spin laboratory settings
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
open Mesh
variable {T δ : ℝ} {n m : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {N : Bath F a} {q p : ℕ}

theorem finite_moment_rate (ha : 0 < a) (hT : 0 < T) (M : Bath E a) (N : Bath F a)
    (hn : 1 ≤ q+p) (K : Letters q) (J : Letters p) :
    gap T M N K J ≤ price a T (2*a*T) ^ (q+p) * L (oneBit T M N) ^ 2 *
      (oneBit T M N) ^ (1/((q+p : ℕ) : ℝ)) :=
  moment_rate ha hT hn (oneBit_nonneg _ _ _) (oneBit_le_one _ _ _)
    (finite_tests ha.le hT le_rfl q p hn K J)

theorem finite_moment_zero (ha : 0 < a) (hT : 0 < T) (hd : oneBit T M N = 0)
    (K : Letters q) (J : Letters p) : gap T M N K J = 0 := by
  by_cases hn : 1 ≤ q+p
  · exact moment_zero ha hT hn (finite_tests ha.le hT hd.le q p hn K J)
  obtain rfl : q = 0 := by omega
  obtain rfl : p = 0 := by omega
  simp [gap, moment_empty]

open Filter
open scoped Topology

theorem finite_inverse (ha : 0 < a) (hT : 0 < T) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ M : Bath E a, ∀ N : Bath F a,
      oneBit T M N ≤ δ → dyson T M N ≤ modulus δ := by
  filter_upwards [dyson_inverse (E := E) (F := F) ha hT] with δ hd
  exact fun M N h => hd M N (finite_tests ha.le hT h)

theorem finite_zero (ha : 0 < a) (hT : 0 < T) (hd : oneBit T M N = 0) :
    dyson T M N = 0 := dyson_zero ha hT (finite_tests ha.le hT hd.le)

#print axioms finite_moment_rate
#print axioms finite_moment_zero
#print axioms finite_inverse
#print axioms finite_zero

end QuantumLearning.Control.Spin
