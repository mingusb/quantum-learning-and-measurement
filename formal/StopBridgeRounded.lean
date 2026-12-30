import StopBridgeHarmonic
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

def oddDen (j : ℕ) : ℝ := 2 * j + 1

def inverseSquare (j : ℕ) := 1 / oddDen j ^ 2

def counts (n j : ℕ) := n / (2*j + 1)^2

lemma oddDen_pos (j : ℕ) : 0 < oddDen j := by unfold oddDen; positivity

lemma unit_sum_eq (L : ℕ) : ∑ j ∈ range L, 1 / oddDen j = shifted L 0 := by
  simp [oddDen,shifted]

lemma inverseSquare_succ (j : ℕ) :
    inverseSquare (j+1) ≤ (1 / (j+1:ℝ) - 1 / (j+2:ℝ)) / 4 := by
  rw [inverseSquare,oddDen,Nat.cast_succ]
  field_simp
  linarith

lemma inverseSquare_sum (L : ℕ) : ∑ j ∈ range L, inverseSquare j ≤ 5/4 := by
  cases L with
  | zero => norm_num
  | succ L =>
    have hh := sum_le_sum (s:=range L) fun j _ => inverseSquare_succ j
    have he := sum_range_sub' (fun j : ℕ => 1 / (j+1:ℝ)) L
    simp only [Nat.cast_zero,zero_add,div_one,Nat.cast_succ,add_assoc,one_add_one_eq_two] at he
    rw [← sum_div,he] at hh
    rw [sum_range_succ',show inverseSquare 0 = 1 by norm_num [inverseSquare,oddDen]]
    linarith [show 0 ≤ 1 / (L+1:ℝ) by positivity]

lemma counts_zero (n : ℕ) : counts n 0 = n := by simp [counts]

lemma counts_antitone (n : ℕ) : Antitone (counts n) := by
  intro i j hij
  exact Nat.div_le_div_left (Nat.pow_le_pow_left (by omega : 2*i+1 ≤ 2*j+1) _) (by positivity)

lemma counts_upper (n j : ℕ) : (counts n j : ℝ) ≤ n * inverseSquare j := by
  unfold counts inverseSquare oddDen
  refine Nat.cast_div_le.trans_eq ?_
  push_cast
  ring

lemma counts_lower (n j : ℕ) : n * inverseSquare j ≤ (counts n j : ℝ) + 1 := by
  have hh := Nat.lt_div_mul_add (a:=n) (show 0 < (2*j+1)^2 by positivity)
  have he : (n:ℝ) < (counts n j:ℝ) * (2*j+1:ℝ)^2 + (2*j+1:ℝ)^2 := by
    unfold counts
    exact_mod_cast hh
  rw [inverseSquare,oddDen,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith

lemma counts_energy (n j : ℕ) : oddDen j * (counts n j:ℝ) ≤ n * (1 / oddDen j) := by
  have hp := oddDen_pos j
  refine (mul_le_mul_of_nonneg_left (counts_upper n j) hp.le).trans_eq ?_
  rw [inverseSquare]
  field_simp

lemma counts_root (n j : ℕ) : √(n:ℝ) * (1 / oddDen j) - 1 ≤ √(counts n j:ℝ) := by
  have he := counts_lower n j
  have hp := oddDen_pos j
  rw [sub_le_iff_le_add]
  have hh : √(n:ℝ) * (1 / oddDen j) = √(n * inverseSquare j) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _),inverseSquare,Real.sqrt_div zero_le_one,
      Real.sqrt_one,Real.sqrt_sq hp.le]
  rw [hh]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,he.trans ?_⟩
  linarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (counts n j)),
    Real.sqrt_nonneg (counts n j:ℝ)]

#print axioms inverseSquare_sum
#print axioms counts_root
#print axioms counts_energy
end QuantumLearning.StopBridge.Prices
