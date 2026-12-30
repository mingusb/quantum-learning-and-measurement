import LearnBridgeDarkExpense

/-!
# Frequency allocation across the anchor and the screening surveys
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

theorem in_frame (hn : n ∈ frame J) : Bands.level n ≤ J := by
  rw [Bands.level]
  by_cases hz : n.natAbs = 0
  · simp [hz]
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hz (frame_iff.mp hn))

theorem at_shell (n : ℤ) : n ∈ shell (Bands.level n) := by
  rw [shell_iff,Bands.level]
  refine ⟨Nat.lt_pow_succ_log_self (by decide) n.natAbs,?_⟩
  by_cases hz : n.natAbs = 0
  · simp [hz]
  exact Or.inr (le_of_not_gt fun h => (Nat.log_lt_of_lt_pow hz h).false)

structure Board (ι : Type) [Fintype ι] (M G s : ℝ) where
  device : BinaryDevice
  tune : Tuning M G
  δ : ℝ
  A : ℝ
  K : ℕ
  J : ℕ
  r : ℕ
  m : ℕ
  j : ℕ
  mass : 0 ≤ M
  threshold : 0 ≤ A
  layout : Layout s δ K J
  ladder : Ladder (2 * size J) r m
  power : Exponent s (2*j)

namespace Board

variable (d₀ : Board ι M G s)

def lo := (frame d₀.J).filter (fun n => ¬Active s d₀.K (Bands.level n))

def hi := (frame d₀.J).filter (fun n => Active s d₀.K (Bands.level n))

theorem lo_mem (n : d₀.lo) :
    n.val ∈ frame d₀.J ∧ ¬ Active s d₀.K (Bands.level n.val) := mem_filter.mp n.prop

theorem hi_mem (n : d₀.hi) :
    n.val ∈ frame d₀.J ∧ Active s d₀.K (Bands.level n.val) := mem_filter.mp n.prop

theorem disjoint (n : d₀.lo) : n.val ∉ d₀.hi :=
  fun h => (d₀.lo_mem n).2 (mem_filter.mp h).2

theorem split_frame (f : ℤ → ℝ) : ∑ n ∈ frame d₀.J, f n =
    ∑ n : d₀.lo, f n.val + ∑ n : d₀.hi, f n.val := by
  rw [sum_coe_sort,sum_coe_sort,add_comm]
  exact (sum_filter_add_sum_filter_not _ (fun n => Active s d₀.K (Bands.level n)) _).symm

theorem anchor_mem (hs : 1 < s) (hn : n ∈ shell d₀.K) : n ∈ d₀.lo := by
  refine mem_filter.mpr ⟨frame_mono d₀.layout.le (frame_iff.mpr (shell_iff.mp hn).1),?_⟩
  simp [Active,shell_level hn,hs.not_ge]

def slot (n : ℤ) := Issue.order d₀.device d₀.tune ι s d₀.δ
  (resolution s d₀.δ d₀.K d₀.J (Bands.level n)) d₀.r (Bands.level n)

def stages (n : ℤ) := orders d₀.device (allowance ι M s (Bands.level n))
  (pitch s d₀.δ d₀.J (Bands.level n)) (2*size d₀.J) d₀.m

def thresholdAt (n : ℤ) := spread ι M s d₀.A * pitch s d₀.δ d₀.J (Bands.level n)

theorem permitted (hn : n ∈ frame d₀.J) :
    Certified d₀.device (allowance ι M s (Bands.level n))
      (pitch s d₀.δ d₀.J (Bands.level n)) (d₀.thresholdAt n) (2*size d₀.J) (d₀.stages n) := by
  have ht := pitch_pos s d₀.layout.frame.accuracy d₀.J (Bands.level n)
  refine certified d₀.device d₀.ladder (allowance_nonneg ι d₀.mass _ _) ht
    ((pitch_le d₀.power.positive d₀.layout.frame.accuracy (in_frame hn)).trans
    d₀.layout.frame.small) ?_
  exact le_mul_of_one_le_left ht.le (spread_ge ι d₀.mass _ d₀.threshold)

#print axioms split_frame
#print axioms permitted

end Board
end Dark
end QuantumLearning.Stationary
