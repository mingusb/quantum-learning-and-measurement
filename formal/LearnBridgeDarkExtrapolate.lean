import LearnBridgeDarkTiling

/-!
# Extrapolation from a lower band without recovering a single polynomial coefficient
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

namespace Leak

variable {z : Fin l → ℤ} {H : ℝ}

variable {d : ℕ}

def transferFactor (s : ℝ) := 16 * ⌊s⌋₊ * baseCost ⌊s⌋₊

theorem transferFactor_nonneg (s : ℝ) : 0 ≤ transferFactor s := by
  have := baseCost_pos ⌊s⌋₊
  unfold transferFactor
  positivity

theorem extrapolate (hp : Moment P s) (hq : Moment Q s) (hs : 1 < s)
    (hℓ : 2*⌊s⌋₊ ≤ 2^ℓ) (hn : size ℓ ≤ |(n:ℝ)|) :
    size ℓ * near (stencil P s n) (stencil Q s n) ≤
      transferFactor s * (size ℓ / |(n:ℝ)|)^2 *
        ∑ i ∈ shell ℓ, near (stencil P s i) (stencil Q s i) := by
  have hs' := zero_lt_one.trans hs
  have hl : 0 < ⌊s⌋₊ := Nat.floor_pos.mpr hs.le
  obtain ⟨d,ht⟩ := tiling hl hℓ
  have hh : size ℓ ≤ 4*(⌊s⌋₊:ℝ)*d := by unfold size; exact_mod_cast ht.hi
  have he := sum_le_sum (s := univ) (fun r : Fin d => fun _ =>
    near_transfer hp hq hs' (ht.nodes n r) hn rfl)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at he
  have hc := baseCost_pos ⌊s⌋₊
  have hj := he.trans (mul_le_mul_of_nonneg_left
    (ht.sum n (fun i => near (stencil P s i) (stencil Q s i)) (fun _ => near_pos _ _))
    (by positivity))
  refine (mul_le_mul_of_nonneg_right hh (near_pos _ _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 4*(⌊s⌋₊:ℝ))).trans_eq ?_
  unfold transferFactor
  ring

theorem shell_close (hp : Moment P s) (hq : Moment Q s) (hs : 0 < s)
    (hℓ : ℓ ≠ 0) (F : ℤ → Feature ι)
    (hP : ∑ i ∈ shell ℓ, near (F i) (target P i) ≤ a)
    (hQ : ∑ i ∈ shell ℓ, near (F i) (target Q i) ≤ a) :
    ∑ i ∈ shell ℓ, near (stencil P s i) (stencil Q s i) ≤
      2 * (scale ι M s / dyad ℓ s + a) := by
  have he (i : ℤ) :
      near (stencil P s i) (stencil Q s i) ≤
        (near (target P i) (stencil P s i) + near (F i) (target P i)) +
        (near (target Q i) (stencil Q s i) + near (F i) (target Q i)) := by
    refine (near_trans _ (F i) _).trans (add_le_add ?_ ?_)
    · rw [near_symm (stencil P s i),add_comm]
      exact near_trans _ _ _
    rw [add_comm]
    exact near_trans _ _ _
  refine (sum_le_sum fun i _ => he i).trans ?_
  simp only [sum_add_distrib]
  rw [two_mul]
  exact add_le_add (add_le_add (band hp hs hℓ) hP) (add_le_add (band hq hs hℓ) hQ)

#print axioms extrapolate
#print axioms shell_close

end Leak
end Dark
end QuantumLearning.Stationary
