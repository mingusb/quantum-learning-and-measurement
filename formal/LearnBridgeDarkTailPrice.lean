import LearnBridgeDarkTail

/-!
# Tail price for joint signed features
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

theorem power_pair (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ b+c)
    (p : ℕ) : a^p ≤ 2^p * (b^p+c^p) := by
  rcases le_total b c with hbc | hbc
  · refine (pow_le_pow_left₀ ha (show a ≤ 2*c by linarith) p).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hb _)) (by positivity)
  refine (pow_le_pow_left₀ ha (show a ≤ 2*b by linarith) p).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hc _)) (by positivity)

theorem power_three (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a ≤ b+c+d)
    (p : ℕ) : a^p ≤ 3^p * (b^p+c^p+d^p) := by
  have hh : a ≤ 3*max (max b c) d := by
    linarith [le_max_left b c,le_max_right b c,le_max_right (max b c) d,le_max_left (max b c) d]
  refine (pow_le_pow_left₀ ha hh p).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hb' := pow_nonneg hb p
  have hc' := pow_nonneg hc p
  have hd' := pow_nonneg hd p
  rcases le_total (max b c) d with h | h
  · rw [max_eq_right h]
    linarith
  rw [max_eq_left h]
  rcases le_total b c with h | h
  · rw [max_eq_right h]
    linarith
  rw [max_eq_left h]
  linarith

def tailPrice (ι : Type) [Fintype ι] (M s A : ℝ) (p : ℕ) :=
  3^p * (2*(bandFactor ι M s * geom s)^p + 4*anchorFactor ι M s A ^ p * geom 1)

theorem tailPrice_nonneg (ι : Type) [Fintype ι] (hm : 0 ≤ M) (hs : 0 < s)
    (ha : 0 ≤ A) (p : ℕ) : 0 ≤ tailPrice ι M s A p := by
  have := bandFactor_nonneg ι hm s
  have := anchorFactor_nonneg ι hm s ha
  have := geom_pos hs
  have := geom_pos zero_lt_one
  unfold tailPrice
  positivity

theorem price_tail (hp : Moment P s) (hq : Moment Q s) (hd : Layout s δ K J)
    (hP : Anchor P s δ A K F) (hQ : Anchor Q s δ A K F) (hA : 0 ≤ A)
    (he : Exponent s p₀) (hS : ∀ n ∈ S, n ∉ frame J) :
    ∑ n ∈ S, near (target P n) (target Q n)^p₀ ≤ tailPrice ι M s A p₀ * δ^p₀ := by
  have h (n : ℤ) : near (target P n) (target Q n) ≤
      residual P s n + residual Q s n + near (base P s n) (base Q s n) := by
    unfold residual
    have hh := near_trans (base P s n) (base Q s n) (target Q n)
    rw [near_symm (base Q s n) (target Q n)] at hh
    linarith [near_trans (target P n) (base P s n) (target Q n)]
  have he' : 1 ≤ p₀ := by have := he.four; omega
  have hr (W : Spectrum ι M) (hw : Moment W s) :
      ∑ n ∈ S, residual W s n^p₀ ≤ (bandFactor ι M s * geom s * δ)^p₀ :=
    (sum_power S _ (residual_nonneg W s) he').trans (pow_le_pow_left₀
      (sum_nonneg fun _ _ => residual_nonneg _ _ _) (residual_tail hw hd hS) _)
  refine (sum_le_sum fun n _ => power_three (near_pos _ _) (residual_nonneg _ _ _)
    (residual_nonneg _ _ _) (near_pos _ _) (h n) p₀).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hr P hp) (hr Q hq))
    (base_tail hp hq hd hP hQ hA he hS)) (by positivity : 0 ≤ (3:ℝ)^p₀)).trans_eq ?_
  rw [mul_pow (_ * geom s) δ,tailPrice]
  ring

#print axioms price_tail

end Dark
end QuantumLearning.Stationary
