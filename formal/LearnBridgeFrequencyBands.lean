import LearnBridgeFrequencyRun

/-!
# A dyadic partition of all integer frequencies, including the zero mode
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Bands

variable {j J K : ℕ} {σ B A L ε δ C : ℝ} {S : Finset ℤ}
  {P Q : Spectrum ι M}

def size (j : ℕ) := (2:ℝ)^j
def frame (j : ℕ) := Finset.Ioo (-(2:ℤ)^(j+1)) (2^(j+1))
def shell : ℕ → Finset ℤ
  | 0 => frame 0
  | j+1 => frame (j+1) \ frame j

def level (n : ℤ) := Nat.log 2 n.natAbs

theorem size_zero : size 0 = 1 := pow_zero _
theorem size_succ (j : ℕ) : size (j+1) = size j * 2 := pow_succ _ _
theorem size_pos (j : ℕ) : 0 < size j := by unfold size; positivity
theorem size_one (j : ℕ) : 1 ≤ size j := one_le_pow₀ (by norm_num)
theorem size_mono : Monotone size := fun _ _ h => pow_le_pow_right₀ (by norm_num) h

theorem frame_iff : n ∈ frame j ↔ n.natAbs < 2^(j+1) := by
  rw [frame,mem_Ioo,← abs_lt,Int.abs_eq_natAbs]
  exact_mod_cast Iff.rfl

theorem frame_mono : Monotone frame := by
  intro j k h n hn
  exact frame_iff.mpr ((frame_iff.mp hn).trans_le (pow_le_pow_right₀ (by decide) (by omega)))

theorem shell_iff : n ∈ shell j ↔
    n.natAbs < 2^(j+1) ∧ (j = 0 ∨ 2^j ≤ n.natAbs) := by
  cases j <;> simp [shell,frame_iff]

theorem shell_level (h : n ∈ shell j) : level n = j := by
  obtain ⟨hu,hl⟩ := shell_iff.mp h
  by_cases hz : n.natAbs = 0
  · have hj : j = 0 := hl.resolve_right (by rw [hz]; exact not_le.mpr (by positivity))
    rw [level,hz,Nat.log_zero_right,hj]
  exact Nat.log_eq_of_pow_le_of_lt_pow
    (hl.elim (fun e => by rw [e,pow_zero]; omega) id) hu

theorem frame_card (j : ℕ) : ((frame j).card : ℝ) ≤ 4 * size j := by
  rw [frame,Int.card_Ioo]
  have h : ((2:ℤ)^(j+1) - -2^(j+1) - 1).toNat ≤ 4 * (2:ℕ)^j := by
    rw [pow_succ]
    have h' : (2:ℤ)^j = ↑((2:ℕ)^j) := by push_cast; rfl
    rw [h']
    omega
  unfold size
  exact_mod_cast h

theorem shell_card (j : ℕ) : ((shell j).card : ℝ) ≤ 4 * size j := by
  refine le_trans ?_ (frame_card j)
  have h : shell j ⊆ frame j := fun _ hn => frame_iff.mpr (shell_iff.mp hn).1
  exact_mod_cast card_le_card h

theorem shell_frequency (hj : j ≠ 0) (h : n ∈ shell j) : size j ≤ |(n:ℝ)| := by
  have hh := (shell_iff.mp h).2.resolve_left hj
  rw [size,← Int.cast_abs,Int.abs_eq_natAbs]
  exact_mod_cast hh

theorem frame_sum (f : ℤ → ℝ) (J : ℕ) :
    ∑ n ∈ frame J, f n = ∑ j ∈ range (J+1), ∑ n ∈ shell j, f n := by
  induction J with
  | zero => simp [shell]
  | succ J ih =>
    rw [sum_range_succ,← ih,add_comm (∑ n ∈ frame J, f n),shell,sum_sdiff (frame_mono (Nat.le_succ J))]

theorem encloses (S : Finset ℤ) (J : ℕ) : ∃ K, J ≤ K ∧ S ⊆ frame K := by
  refine ⟨max J (S.sup Int.natAbs),le_max_left _ _,fun n hn => frame_iff.mpr ?_⟩
  exact lt_trans (Nat.lt_succ_of_le ((le_sup (f := Int.natAbs) hn).trans
    (le_max_right _ _))) Nat.lt_two_pow_self

#print axioms shell_level
#print axioms shell_card
#print axioms frame_sum
#print axioms encloses

end Bands
end QuantumLearning.Stationary
