import LearnBridgeWickTelescope
import LearnBridgeSeriesTail

/-!
# Entire convergence of the symmetrized Wick series for a receiver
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

def term (P : Spectrum ι M) (n : ℕ) := R.raw P n [] / (n.factorial : ℂ)

def response (P : Spectrum ι M) := ∑' n : ℕ, R.term P n

theorem norm_term (P : Spectrum ι M) (n : ℕ) :
    ‖R.term P n‖ ≤ majorant 1 (growth M G) n := by
  rw [term,norm_div,Complex.norm_natCast,majorant,one_mul]
  exact div_le_div_of_nonneg_right ((R.raw_test P n).bounded _) (by positivity)

theorem term_summable (P : Spectrum ι M) : Summable (R.term P) :=
  Summable.of_norm_bounded (majorant_sum 1 _).summable (R.norm_term P)

theorem response_bound (P : Spectrum ι M) : ‖R.response P‖ ≤ Real.exp (growth M G) := by
  refine ((R.term_summable P).hasSum.norm_le_of_bounded (majorant_sum 1 _)
    (R.norm_term P)).trans_eq (one_mul _)

theorem response_split (P : Spectrum ι M) :
    R.response P = R.word [] + ∑' n : ℕ, R.term P (n+1) := by
  rw [response,(R.term_summable P).tsum_eq_zero_add]
  simp only [term,raw_zero,Nat.factorial_zero,Nat.cast_one,div_one]

theorem different_term (h : R.Local P Q d) (hd : 0 ≤ d) (n : ℕ) :
    ‖R.term P (n+1) - R.term Q (n+1)‖ ≤ majorant (4*d) (4*growth M G) n := by
  rw [term,term,← sub_div,norm_div,Complex.norm_natCast]
  have hg := growth_nonneg P G
  have hn : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self
  have h₂ : ((n:ℝ)+1)^2 ≤ 4^n := by
    refine (pow_le_pow_left₀ (by positivity) hn 2).trans_eq ?_
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  refine (div_le_div_of_nonneg_right (R.telescope h hd n []) (by positivity)).trans ?_
  rw [List.length_nil,Nat.cast_zero,zero_add,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,majorant,mul_pow]
  calc
    _ = 4*d * ((((n:ℝ)+1)^2 * growth M G ^ n) / n.factorial) := by
      field_simp
      ring
    _ ≤ _ := by rw [mul_pow (4:ℝ)]; gcongr

#print axioms term_summable
#print axioms response_bound
#print axioms different_term

end Receiver
end Wick
end QuantumLearning.Stationary
