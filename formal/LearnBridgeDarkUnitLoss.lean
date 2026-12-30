import LearnBridgeDarkAnchorEvent

/-!
# Loss bounds on each side of the frequency partition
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

namespace Board
open Issue

variable (d₀ : Board ι M G s)
variable [Nonempty ι]

theorem share_nonneg (P : Spectrum ι M) (n : ℤ) : 0 ≤ d₀.share P n := by
  have hδ := d₀.layout.frame.accuracy
  have := (output_pos d₀.tune ι (2*d₀.j)).trans_le
    (gain_ge d₀.tune ι s d₀.mass d₀.threshold _)
  have := screenLoss_nonneg P s hδ d₀.K d₀.J (2*d₀.j) n
  have := reserve_nonneg P s n
  have := size_pos d₀.J
  have := anchorFactor_nonneg ι d₀.mass s d₀.threshold
  have := fine_pos s hδ (Bands.level n)
  unfold share
  positivity

theorem early_share (hp : Moment P s) (n : d₀.lo) :
    (d₀.survey P).avg (fun x => near (d₀.earlyTable x n) (target P n)^(2*d₀.j)) ≤
      d₀.share P n := by
  have hδ := d₀.layout.frame.accuracy
  have := fine_pos s hδ (Bands.level n)
  have := anchorFactor_nonneg ι d₀.mass s d₀.threshold
  have := size_pos d₀.J
  have := reserve_nonneg P s n
  refine (d₀.early_moment hp n _).trans (mul_le_mul (gain_ge _ _ _ d₀.mass d₀.threshold _)
    ?_ (by positivity) ((output_pos _ _ _).trans_le (gain_ge _ _ _ d₀.mass d₀.threshold _)).le)
  linarith [screenLoss_nonneg P s hδ d₀.K d₀.J (2*d₀.j) n,
    show 0 ≤ d₀.δ^(2*d₀.j) / size d₀.J by positivity,
    show 0 ≤ anchorFactor ι M s d₀.A ^ (2*d₀.j) * fine s d₀.δ (Bands.level n) ^ (2*d₀.j)
      by positivity]

omit [Nonempty ι] in
theorem future_forecast (hp : Moment P s) {x : d₀.Early} (hx : d₀.Good P x) (n : d₀.hi) :
    Forecast P n (d₀.reference x n) (allowance ι M s (Bands.level n))
      (pitch s d₀.δ d₀.J (Bands.level n)) (d₀.thresholdAt n) (residual P s n)
      (anchorFactor ι M s d₀.A * fine s d₀.δ (Bands.level n)) :=
  forecast hp (d₀.anchorFit x).prop.1 d₀.layout hx (chooseAnchor_good d₀.mass hp hx)
    d₀.threshold (d₀.hi_mem n).2 (at_shell n)

theorem late_moment (hp : Moment P s) (n : d₀.hi) :
    ((d₀.slot n).law d₀.device d₀.tune P n).avg (fun y =>
      near ((d₀.slot n).guess d₀.device d₀.tune y) (target P n) ^ (2*d₀.j)) ≤
    outputFactor d₀.tune ι (2*d₀.j) * (pitch s d₀.δ d₀.J (Bands.level n) ^ (2*d₀.j) +
      d₀.δ^(2*d₀.j)*reserve P s n^d₀.j) := by
  have hδ := d₀.layout.frame.accuracy
  have h := order_moment d₀.device d₀.tune d₀.r d₀.j hp d₀.power.positive hδ
    (resolution_pos s hδ d₀.K d₀.J (Bands.level n)) (at_shell n)
  have he : resolution s d₀.δ d₀.K d₀.J (Bands.level n) =
      pitch s d₀.δ d₀.J (Bands.level n) := ite_eq_left (d₀.hi_mem n).2
  refine h.trans_eq ?_
  rw [he]

theorem late_share (hp : Moment P s) {x : d₀.Early} (hx : d₀.Good P x) (n : d₀.hi) :
    (screen d₀.device d₀.tune P n (d₀.stages n)).avg (fun w =>
      ((d₀.slot n).law d₀.device d₀.tune P n).avg (fun y =>
        near (d₀.selected x n w y) (target P n) ^ (2*d₀.j))) ≤ d₀.share P n := by
  have hδ := d₀.layout.frame.accuracy
  have hp' := pitch_pos s hδ d₀.J (Bands.level n)
  have h₁ := reserve_nonneg P s n
  have h₂ := size_pos d₀.J
  have h₃ := fine_pos s hδ (Bands.level n)
  have hq := output_pos d₀.tune ι (2*d₀.j)
  refine (selected_risk d₀.tune (d₀.permitted (d₀.hi_mem n).1)
    (d₀.future_forecast hp hx n) d₀.ladder hq.le (by positivity :
      0 ≤ d₀.δ^(2*d₀.j)*reserve P s n^d₀.j) (by have := d₀.power.four; omega : 2 ≤ 2*d₀.j)
    (rfl : d₀.thresholdAt n = spread ι M s d₀.A * pitch s d₀.δ d₀.J (Bands.level n))
    ((d₀.slot n).law d₀.device d₀.tune P n) ((d₀.slot n).guess d₀.device d₀.tune)
    (d₀.late_moment hp n)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ ((hq.trans_le (gain_ge _ _ _ d₀.mass d₀.threshold _)).le)
  have hh := div_le_div₀ (pow_nonneg hδ.le _) (pow_le_pow_left₀ hp'.le
    (pitch_le d₀.power.positive hδ (in_frame (d₀.hi_mem n).1)) (2*d₀.j))
    h₂ (show size d₀.J ≤ 2*size d₀.J by linarith)
  simp only [screenLoss,ite_eq_left (d₀.hi_mem n).2,mul_pow]
  linarith [pow_nonneg h₃.le (2*d₀.j)]

#print axioms early_share
#print axioms late_share

end Board
end Dark
end QuantumLearning.Stationary
