import LearnBridgeDarkRisk

/-!
# First and subsequent stage loads in a common unit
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

def startup (B : BinaryDevice) (t x : ℝ) (r : ℕ) :=
  (1 + Info.depth (r+1) x * fog t B.ρ) / t

theorem startup_le (B : BinaryDevice) (ht : 0 < t) (hx : 1 ≤ x) (r : ℕ) :
    (1+fog t B.ρ)/t ≤ startup B t x r :=
  div_le_div_of_nonneg_right (add_le_add le_rfl
    (le_mul_of_one_le_left (fog_nonneg ht B.rho_nonneg) (Info.depth_one _ hx))) ht.le

theorem startup_pos (B : BinaryDevice) (ht : 0 < t) (hx : 1 ≤ x) (r : ℕ) :
    0 < startup B t x r := by
  have := fog_nonneg ht B.rho_nonneg
  exact lt_of_lt_of_le (by positivity) (startup_le B ht hx r)

theorem initial_load (B : BinaryDevice) (hl : Ladder x r m₀) (ht : 0 < t) (h : ℝ) :
    request B t h (rung x m₀ 0) 1 ≤
      4 * startup B t x r + rung x m₀ 0 * surcharge t h := by
  rw [hl.initial,request,startup]
  field_simp
  linarith

theorem later_load (B : BinaryDevice) (hl : Ladder x r m₀)
    (hi : i₀ ≤ m₀) (ht : 0 < t) (h : ℝ) :
    request B t h (rung x m₀ i₀) (i₀+1) ≤
      rung x m₀ i₀ * startup B t x r + rung x m₀ i₀ * surcharge t h := by
  have hu := startup_le B ht hl.large.le r
  have hx : 0 ≤ rung x m₀ i₀ := by linarith [hl.minimum i₀]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hu hx) le_rfl)
  rw [request]
  field_simp
  linarith [hl.linear hi]

def charge (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (u : ℝ)
    (U : Feature ι) (steps : Fin (m₀+1) → ℕ) (i : Fin (m₀+1)) :=
  (screen B T P n steps).avg (fun w => mark (Ready B T u U w i.val))

theorem charge_unit (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (u : ℝ)
    (U : Feature ι) (steps : Fin (m₀+1) → ℕ) (i : Fin (m₀+1)) :
    charge B T P n u U steps i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Law.nonneg _ fun _ => mark_pos _, Law.upper _ fun _ => mark_le _⟩

theorem sweep_expected (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (u : ℝ)
    (U : Feature ι) (steps : Fin (m₀+1) → ℕ) :
    (screen B T P n steps).avg (fun w => B.κ * (sweepCost B T u U w:ℝ)) =
      (width ι:ℝ) * ∑ i, steps i * B.κ * charge B T P n u U steps i := by
  simp only [sweepCost,Nat.cast_sum,mul_sum,asked_cast,Law.sum_avg,Law.left,charge,mul_assoc]

#print axioms initial_load
#print axioms sweep_expected

end Dark
end QuantumLearning.Stationary
