import LearnBridgeDarkSparse

/-!
# Predetermined sample sizes pay separately for the background and local power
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

theorem incident (hs : 0 < s) (hn : n ∈ shell ℓ) (w : ℝ) :
    weight n w ≤ 4/(size ℓ)^2 + weight n w * profile s w / dyad ℓ s := by
  have hw := weight_pos n w
  have hp := zero_le_one.trans (profile_one s w)
  have hd := dyad_pos ℓ s
  by_cases h : ℓ = 0
  · rw [h,size_zero]
    have := dyad_pos 0 s
    exact (weight_le n w).trans ((by norm_num : (1:ℝ) ≤ 4/1^2).trans
      (le_add_of_nonneg_right (by positivity)))
  rcases le_total |w| (size ℓ) with hl | hl
  · exact (low_weight h hn hl).trans (le_add_of_nonneg_right (by positivity))
  have he : dyad ℓ s ≤ profile s w :=
    (Real.rpow_le_rpow (size_pos _).le hl hs.le).trans (le_add_of_nonneg_left zero_le_one)
  exact le_add_of_nonneg_of_le (by positivity)
    ((le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left he hw))

theorem far_bound (hp : Moment P s) (hs : 0 < s) (hn : n ∈ shell ℓ) :
    P.power n ≤ 4*M/(size ℓ)^2 + localPower P s n / dyad ℓ s := by
  have hi := (localPower_int hp n).div_const (dyad ℓ s)
  have hh := integrable_const (4/(size ℓ)^2) (μ := P.ν)
  refine (integral_mono (P.weight_int n) (hh.add hi) (incident hs hn)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hh hi,integral_const,smul_eq_mul,integral_div]
  exact add_le_add ((mul_le_mul_of_nonneg_right P.mass
    (by positivity : 0 ≤ 4/(size ℓ)^2)).trans_eq (by ring)) le_rfl

def haze (M : ℝ) (ℓ : ℕ) := 8*M/(size ℓ)^2

theorem haze_nonneg (hm : 0 ≤ M) (ℓ : ℕ) : 0 ≤ haze M ℓ := by unfold haze; positivity

theorem local_bound (hp : Moment P s) (hs : 0 < s) (hn : n ∈ shell ℓ) :
    P.both n ≤ haze M ℓ + reserve P s n / dyad ℓ s := by
  refine (add_le_add (far_bound hp hs hn) (far_bound hp hs (shell_negative.mpr hn))).trans_eq ?_
  unfold haze reserve
  ring

theorem fixed_variance (hp : Moment P s) (hs : 0 < s) (hn : n ∈ shell ℓ)
    (h₀ : B.ρ + haze M ℓ ≤ k * B.κ * t^2)
    (h₁ : 1 / dyad ℓ s ≤ k * B.κ * δ^2) :
    B.ρ+P.both n ≤ k*B.κ*t^2 + k*B.κ*δ^2*reserve P s n := by
  have he := mul_le_mul_of_nonneg_right h₁ (reserve_nonneg P s n)
  rw [one_div,inv_mul_eq_div] at he
  linarith [local_bound hp hs hn]

#print axioms local_bound
#print axioms fixed_variance

end Dark
end QuantumLearning.Stationary
