import LearnBridgeDarkKeep

/-!
# Total cost in loss of screening out a large mode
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

variable {steps : Fin (m₀+1) → ℕ} {U : Feature ι}

variable {e : ℝ}

theorem stages_summable (p : ℕ) (hp : 2 ≤ p) (m : ℕ) :
    ∑ i ∈ range m, 1/((i:ℝ)+1)^p ≤ 2 := by
  have hh (i : ℕ) :
      1/((i:ℝ)+1)^p ≤ 2/((i:ℝ)+1)-2/(((i+1:ℕ):ℝ)+1) := by
    refine (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ i+1) hp)).trans ?_
    push_cast
    field_simp
    linarith
  refine (sum_le_sum (fun i _ => hh i)).trans ?_
  rw [sum_range_sub']
  simp
  positivity

variable [Nonempty ι]

theorem missed (T : Tuning M G) (hc : Certified B h t u x steps)
    (h₀ : radius U ≤ h) (hu : 2*threshold T ι*u ≤ near (target P n) U)
    (hp : 2 ≤ p₀) :
    (screen B T P n steps).avg (fun w => mark (¬ Passed B T u U w)) *
      near (target P n) U ^ p₀ ≤ 2 * factor T ι (2*p₀) * (16*u)^p₀ := by
  have hs (w : Sheet ι steps) : mark (¬ Passed B T u U w) ≤
      ∑ i, mark (¬ Keep B T u U (w i)) := by
    refine mark_union ?_
    intro hh
    by_contra! he
    exact hh (fun i _ => he i)
  refine (mul_le_mul_of_nonneg_right (Law.mono _ hs)
    (pow_nonneg (near_pos _ _) _)).trans ?_
  rw [Law.sum_avg,sum_mul]
  refine le_trans (b := ∑ i : Fin (m₀+1),
    factor T ι (2*p₀) * (16*u)^p₀ * (1/((i.val:ℝ)+1)^p₀)) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [screen_one _ _ _ _ _ i (fun y => mark (¬ Keep B T u U y))]
    refine (fail_large p₀ (hc i).1 h₀ hu).trans_eq ?_
    rw [div_pow]
    ring
  have h₁ := (hc 0).1.accuracy
  have h₂ := factor_pos T ι (2*p₀)
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun i => 1/((i:ℝ)+1)^p₀)]
  exact (mul_le_mul_of_nonneg_left (stages_summable _ hp _) (by positivity :
    0 ≤ factor T ι (2*p₀) * (16*u)^p₀)).trans_eq (by ring)

#print axioms stages_summable
#print axioms missed

end Dark
end QuantumLearning.Stationary
