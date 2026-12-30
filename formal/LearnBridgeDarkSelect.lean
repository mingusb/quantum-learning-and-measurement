import LearnBridgeDarkDrop

/-!
# Independent reporting after the last screening comparison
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

variable [Nonempty ι]

theorem last_pass (T : Tuning M G) (hc : Certified B h t u x steps)
    (hf : Forecast P n U h t u v e) (hl : Ladder x r m₀) :
    (screen B T P n steps).avg (fun w => mark (Passed B T u U w)) ≤
      keepFactor ι * (1/x + fraction t v) := by
  refine (pass_event T hf hc (Fin.last m₀) (Passed B T u U)
    (fun _ hw => hw _ (Fin.last _).isLt)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add hl.last le_rfl)
    (zero_le_one.trans (keepFactor_one ι))

theorem passed_loss (T : Tuning M G) (hc : Certified B h t u x steps)
    (hf : Forecast P n U h t u v e) (hl : Ladder x r m₀)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (p : ℕ) :
    (screen B T P n steps).avg (fun w => mark (Passed B T u U w)) *
      (C * (t^p + a)) ≤ keepFactor ι * C * (t^p/x + t^p * fraction t v + a) := by
  have ht := hf.low
  have hk := keepFactor_one ι
  let b := (screen B T P n steps).avg (fun w => mark (Passed B T u U w))
  have hb : b ≤ keepFactor ι := (Law.upper _ fun _ => mark_le _).trans hk
  have h₁ := mul_le_mul_of_nonneg_right (last_pass T hc hf hl)
    (by positivity : 0 ≤ C*t^p)
  have h₂ := mul_le_mul_of_nonneg_right hb (mul_nonneg hC ha)
  rw [div_eq_mul_one_div]
  unfold b at h₂
  linarith

def decideMode (B : BinaryDevice) (T : Tuning M G) (u : ℝ) (U : Feature ι)
    (w : Sheet ι steps) (y : Feature ι) :=
  if Passed B T u U w then y else U

omit [Nonempty ι] in
theorem mode_loss (B : BinaryDevice) (T : Tuning M G) (u : ℝ) (U V : Feature ι)
    (w : Sheet ι steps) (p : ℕ) (L : Law X) (g : X → Feature ι) :
    L.avg (fun y => near (decideMode B T u U w (g y)) V ^ p) =
      mark (Passed B T u U w) * L.avg (fun y => near (g y) V ^ p) +
      mark (¬ Passed B T u U w) * near V U ^ p := by
  by_cases hh : Passed B T u U w
  · simp [decideMode,hh,mark]
  simp [decideMode,hh,mark,Law.const,near_symm U V]

def riskFactor (T : Tuning M G) (ι : Type) [Fintype ι] (p : ℕ) (C A : ℝ) :=
  keepFactor ι * C + (2^p + dropFactor T ι p * A^p)

theorem riskFactor_pos (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι]
    (p : ℕ) (hC : 0 ≤ C) (ha : 0 ≤ A) :
    0 < riskFactor T ι p C A := by
  have := dropFactor_pos T ι p
  have := zero_lt_one.trans_le (keepFactor_one ι)
  unfold riskFactor
  positivity

#print axioms passed_loss
#print axioms mode_loss

end Dark
end QuantumLearning.Stationary
