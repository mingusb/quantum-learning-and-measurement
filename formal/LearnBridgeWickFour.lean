import LearnBridgeWickSeries

/-!
# The frequency-norm comparison for every bounded receiver in Wick form
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Receiver

variable (R : Receiver ι H G)
variable {P Q : Spectrum ι M} {p : ℕ} {d : ℝ}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

open QuantumLearning.Stationary.Dual

open QuantumLearning.Control (majorant majorant_sum)

def scale (p : ℕ) (M G : ℝ) :=
  4 * (2*G)^2 * constant p * Real.exp (4*growth M G)

theorem scale_nonneg (M G : ℝ) (hp : 1 ≤ p) : 0 ≤ scale p M G := by
  have h := constant_pos hp
  unfold scale
  positivity

theorem response_local (h : R.Local P Q d) (hd : 0 ≤ d) :
    ‖R.response P - R.response Q‖ ≤ 4*d * Real.exp (4*growth M G) := by
  rw [response_split,response_split,add_sub_add_left_eq_sub]
  have h₁ : Summable (fun n => R.term P (n+1)) :=
    (R.term_summable P).comp_injective Nat.succ_injective
  have h₂ : Summable (fun n => R.term Q (n+1)) :=
    (R.term_summable Q).comp_injective Nat.succ_injective
  exact (h₁.hasSum.sub h₂.hasSum).norm_le_of_bounded
    (majorant_sum (4*d) (4*growth M G)) (R.different_term h hd)

theorem four (h : P.Close Q p d) (hp : 1 ≤ p) (hd : 0 ≤ d) :
    ‖R.response P - R.response Q‖ ≤ scale p M G * d := by
  have hc := constant_pos hp
  exact (R.response_local (R.local_dual h hp hd) (by positivity)).trans_eq
    (by unfold scale; ring)

#print axioms response_local
#print axioms four

end Receiver
end Wick
end QuantumLearning.Stationary
