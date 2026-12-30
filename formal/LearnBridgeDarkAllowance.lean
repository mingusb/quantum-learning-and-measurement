import LearnBridgeDarkBoard

/-!
# Summable deterministic loss and cost bounds for a frequency allocation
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

def gain (T : Tuning M G) (ι : Type) [Fintype ι] (s A : ℝ) (p : ℕ) :=
  riskFactor T ι p (outputFactor T ι p) (spread ι M s A)

def risk (T : Tuning M G) (ι : Type) [Fintype ι] (s A : ℝ) (j : ℕ) :=
  gain T ι s A (2*j) * (4 + screenFactor ι M s (2*j) + (4*M)^j +
    (1 + anchorFactor ι M s A ^ (2*j)) * (4 * geom 1))

def expense (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) :=
  ticket T ι * subtotal ι M s + watchFactor ι M s * shareSum s

def share (P : Spectrum ι M) (n : ℤ) :=
  gain d₀.tune ι s d₀.A (2*d₀.j) * (d₀.δ^(2*d₀.j) / size d₀.J +
    screenLoss P s d₀.δ d₀.K d₀.J (2*d₀.j) n +
    d₀.δ^(2*d₀.j) * reserve P s n ^ d₀.j +
    (1 + anchorFactor ι M s d₀.A ^ (2*d₀.j)) *
      fine s d₀.δ (Bands.level n) ^ (2*d₀.j))

def fee (P : Spectrum ι M) (n : ℤ) :=
  ticket d₀.tune ι * reportFee d₀.device P s d₀.δ d₀.K d₀.J d₀.r n +
    watchFee d₀.device P s d₀.δ d₀.K d₀.J d₀.r n

variable [Nonempty ι]

theorem gain_ge (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] (s : ℝ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (p : ℕ) :
    outputFactor T ι p ≤ gain T ι s A p := by
  have := zero_lt_one.trans_le (spread_ge ι hm s ha)
  have := dropFactor_pos T ι p
  exact (le_mul_of_one_le_left (output_pos T ι p).le (keepFactor_one ι)).trans
    (le_add_of_nonneg_right (by positivity))

theorem risk_pos (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 ≤ M) (ha : 0 ≤ A) (he : Exponent s (2*j)) : 0 < risk T ι s A j := by
  have := (output_pos T ι (2*j)).trans_le (gain_ge T ι s hm ha _)
  have := anchorFactor_nonneg ι hm s ha
  have := geom_pos zero_lt_one
  have := screenFactor_pos ι hm he
  unfold risk
  positivity

theorem expense_pos (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 ≤ M) (hs : 0 < s) : 0 < expense T ι s :=
  add_pos (mul_pos (ticket_pos _ _) (subtotal_pos _ hm hs))
    (mul_pos (watchFactor_pos ι hm hs) (shareSum_pos hs))

theorem fee_total (hp : Moment P s) : ∑ n ∈ frame d₀.J, d₀.fee P n ≤
    expense d₀.tune ι s * gross d₀.device s d₀.δ d₀.J d₀.r := by
  have hs := d₀.power.positive
  simp only [fee,sum_add_distrib,← mul_sum,expense,add_mul,mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (report_total _ _ hp d₀.layout)
      (ticket_pos _ _).le) ((watch_total _ _ hp d₀.layout).trans ?_)
  rw [mul_comm (basicFee _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gross_ge _ _ _ _ _)
    (shareSum_pos hs).le) (watchFactor_pos _ d₀.mass hs).le

theorem share_total (hp : Moment P s) : ∑ n ∈ frame d₀.J, d₀.share P n ≤
    risk d₀.tune ι s d₀.A d₀.j * d₀.δ^(2*d₀.j) := by
  have hδ := d₀.layout.frame.accuracy
  have ha := anchorFactor_nonneg ι d₀.mass s d₀.threshold
  have hh : 1 ≤ d₀.j := by have := d₀.power.four; omega
  simp only [share,← mul_sum,sum_add_distrib,risk,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ((output_pos _ _ _).trans_le
    (gain_ge d₀.tune ι s d₀.mass d₀.threshold _)).le
  refine (add_le_add (add_le_add (add_le_add (width_frame hδ d₀.J (2*d₀.j))
    (threshold_sum hp d₀.layout d₀.power))
    (mul_le_mul_of_nonneg_left (reserve_total hp (frame d₀.J) _ hh)
      (pow_nonneg hδ.le (2*d₀.j))))
    (mul_le_mul_of_nonneg_left (fine_frame d₀.power hδ d₀.J)
      (by positivity : 0 ≤ 1+anchorFactor ι M s d₀.A ^ (2*d₀.j)))).trans_eq ?_
  ring

#print axioms fee_total
#print axioms share_total

end Board
end Dark
end QuantumLearning.Stationary
