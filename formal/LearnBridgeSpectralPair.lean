import LearnBridgeModeExpansion

/-!
# The ordered dual estimate applied to actual differences of stationary kernels
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Spectrum

variable (P : Spectrum ι M)
variable (Q : Spectrum ι M)
variable {p : ℕ} {d : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {f g : ℝ → E}

open QuantumLearning.Stationary.Dual

def Close (p : ℕ) (d : ℝ) : Prop :=
  ∀ i j, Price p d (fun n => P.mode i j n - Q.mode i j n)

theorem kernel_reverse (i j : ι) (t s : ℝ) :
    conj (P.kernel i j (t-s)) = P.kernel j i (s-t) := by
  rw [← P.field_pair,← P.field_pair,inner_conj_symm]

theorem diff_reverse (i j : ι) (t s : ℝ) :
    conj (P.diff Q i j (t-s)) = P.diff Q j i (s-t) := by
  rw [diff,diff,map_sub,P.kernel_reverse,Q.kernel_reverse]

variable {P Q}

theorem Close.half (h : P.Close Q p d) (i j : ι) :
    Price p d (fun n => P.half i j n - Q.half i j n) := by
  intro s
  refine le_trans (sum_le_sum fun n _ => ?_) (h i j s)
  simp only [Spectrum.half,← smul_sub,norm_smul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)) _

theorem Close.ordered (h : P.Close Q p d) (hp : 1 ≤ p) (hd : 0 ≤ d)
    (hf : Test time f 1) (hg : Test time g 1) (i j : ι) :
    ‖∫ z in triangle 0 1, P.diff Q i j (z.1-z.2) * inner ℂ (f z.1) (g z.2)‖ ≤
      constant p * d :=
  Dual.ordered (P.diff_expansion Q i j) hp hd (h.half i j) hf hg

theorem Close.reversed (h : P.Close Q p d) (hp : 1 ≤ p) (hd : 0 ≤ d)
    (hf : Test time f 1) (hg : Test time g 1) (i j : ι) :
    ‖∫ z in triangle 0 1, P.diff Q i j (z.2-z.1) * inner ℂ (f z.2) (g z.1)‖ ≤
      constant p * d := by
  rw [← RCLike.norm_conj (K := ℂ),← integral_conj]
  simp only [map_mul,diff_reverse,inner_conj_symm]
  exact h.ordered hp hd hg hf j i

#print axioms Close.ordered
#print axioms Close.reversed

end Spectrum
end QuantumLearning.Stationary
