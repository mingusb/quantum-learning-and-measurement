import LearnBridgeDarkTrench

/-!
# A common prediction on high bands, fixed by the low-frequency observations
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

def Active (s : ℝ) (K ℓ : ℕ) : Prop := s ≤ 1 ∨ K < ℓ

def Anchor (P : Spectrum ι M) (s δ A : ℝ) (K : ℕ) (F : ℤ → Feature ι) : Prop :=
  1 < s → ∑ n ∈ shell K, near (F n) (target P n) ≤ A * (size K * fine s δ K)

def base (P : Spectrum ι M) (s : ℝ) (n : ℤ) :=
  if 1 < s then Leak.stencil P s n else 0

def residual (P : Spectrum ι M) (s : ℝ) (n : ℤ) := near (target P n) (base P s n)

def allowance (ι : Type) [Fintype ι] (M s : ℝ) (ℓ : ℕ) :=
  if 1 < s then Leak.scale ι M s / size ℓ ^ 2 else 0

def bandFactor (ι : Type) [Fintype ι] (M s : ℝ) :=
  Leak.scale ι M s + traceFactor ι * (32*M)

theorem residual_nonneg (P : Spectrum ι M) (s : ℝ) (n : ℤ) :
    0 ≤ residual P s n := near_pos _ _

theorem allowance_nonneg (ι : Type) [Fintype ι] (hm : 0 ≤ M) (s : ℝ) (ℓ : ℕ) :
    0 ≤ allowance ι M s ℓ := by
  have := Leak.scale_nonneg ι hm s
  unfold allowance
  split <;> positivity

theorem bandFactor_nonneg (ι : Type) [Fintype ι] (hm : 0 ≤ M) (s : ℝ) :
    0 ≤ bandFactor ι M s := by
  have := Leak.scale_nonneg ι hm s
  unfold bandFactor traceFactor
  positivity

theorem allowance_bound (hp : Moment P s) (hs : 0 < s) (ha : Active s K ℓ)
    (hn : n ∈ shell ℓ) : radius (base P s n) ≤ allowance ι M s ℓ := by
  rw [base,allowance]
  split
  · rename_i h
    exact Leak.amplitude hp hs (size_one ℓ) (shell_frequency
      (Nat.ne_of_gt ((Nat.zero_le K).trans_lt (ha.resolve_left h.not_ge))) hn)
  simp [radius]

theorem residual_band (hp : Moment P s) (hs : 0 < s) (ha : Active s K ℓ) :
    ∑ n ∈ shell ℓ, residual P s n ≤ bandFactor ι M s / dyad ℓ s := by
  have hh := Leak.scale_nonneg ι P.nonneg s
  have ht : 0 ≤ traceFactor ι := by unfold traceFactor; positivity
  have hm := P.nonneg
  unfold residual base
  by_cases h : 1 < s
  · simp only [ite_eq_left h]
    refine (Leak.band hp hs (Nat.ne_of_gt ((Nat.zero_le K).trans_lt
      (ha.resolve_left h.not_ge)))).trans ?_
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (by positivity : 0 ≤ traceFactor ι * (32*M))) (dyad_pos _ _).le
  simp only [ite_eq_right h]
  refine (sum_le_sum fun n _ => target_zero P n).trans ?_
  rw [← mul_sum]
  have hh' := hp.group hs ℓ
  rw [order,min_eq_left (le_of_not_gt h)] at hh'
  refine (mul_le_mul_of_nonneg_left hh' ht).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hh) (dyad_pos _ _).le

#print axioms allowance_bound
#print axioms residual_band

end Dark
end QuantumLearning.Stationary
