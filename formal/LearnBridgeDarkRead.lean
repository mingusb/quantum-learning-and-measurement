import LearnBridgeDarkMGF

/-!
# Debiasing a binary channel and clipping to the physical interval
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

def seen (B : BinaryDevice) (p : Set.Icc (0:ℝ) 1) : Set.Icc (0:ℝ) 1 :=
  ⟨B.b + B.κ * p.val, by
    constructor
    · exact add_nonneg B.lower (mul_nonneg B.contrast.le p.property.1)
    · linarith [B.upper,B.valid,mul_le_mul_of_nonneg_left p.property.2 B.contrast.le]⟩

theorem seen_channel (B : BinaryDevice) (p : Set.Icc (0:ℝ) 1) :
    coin (seen B p) = B.noisy (coin p) := by
  have h : (coin (seen B p)).p = (B.noisy (coin p)).p := by
    funext y
    cases y <;> simp [coin,seen,BinaryDevice.noisy,BinaryDevice.background]
    ring
  cases hx : coin (seen B p)
  cases hy : B.noisy (coin p)
  simp only [hx,hy] at h
  congr

theorem seen_value (B : BinaryDevice) (p : Set.Icc (0:ℝ) 1) :
    (seen B p).val = B.κ * (B.ρ + p.val) := by rw [mul_add,B.from_rho]; rfl

def shots (B : BinaryDevice) (p : Set.Icc (0:ℝ) 1) (k : ℕ) :=
  iid (coin (seen B p)) k

def reading (B : BinaryDevice) (w : Outcomes k) :=
  min 1 (max 0 ((frequency w - B.b) / B.κ))

theorem reading_range (B : BinaryDevice) (w : Outcomes k) : reading B w ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem reading_one (B : BinaryDevice) (p : Set.Icc (0:ℝ) 1) (w : Outcomes k) :
    |reading B w - p.val| ≤ 1 := by
  have h := reading_range B w
  exact abs_le.mpr ⟨by linarith [h.1,p.property.2],by linarith [h.2,p.property.1]⟩

theorem reading_error (B : BinaryDevice) (p : Set.Icc (0:ℝ) 1) (w : Outcomes k) :
    (k:ℝ) * B.κ * |reading B w - p.val| ≤ |count w - k*(seen B p).val| := by
  rcases k.eq_zero_or_pos with hk | hk
  · simp [hk]
  have h : |reading B w - p.val| ≤ |(frequency w - B.b)/B.κ - p.val| := by
    unfold reading
    have := p.property.1
    have := p.property.2
    grind
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg _) B.contrast.le)).trans_eq ?_
  rw [← abs_of_pos (mul_pos (Nat.cast_pos.mpr hk) B.contrast),← abs_mul]
  have hκ := B.contrast
  unfold frequency count seen
  congr 1
  dsimp
  field_simp
  ring

theorem reading_mgf (B : BinaryDevice) (p : Set.Icc (0:ℝ) 1) (hx : 0 ≤ x) (k : ℕ) :
    (shots B p k).avg (fun w => Real.exp (k * B.κ * x * |reading B w - p.val|)) ≤
      2 * Real.exp (k * B.κ * x * ((B.ρ+p.val)*(Real.exp x - 1))) := by
  refine le_trans ?_ ((absolute_mgf (seen B p) hx k).trans_eq ?_)
  · refine Law.mono _ fun w => Real.exp_le_exp.mpr ?_
    linarith [mul_le_mul_of_nonneg_left (reading_error B p w) hx]
  rw [seen_value]
  ring_nf

#print axioms seen_channel
#print axioms reading_mgf

end Dark
end QuantumLearning.Stationary
