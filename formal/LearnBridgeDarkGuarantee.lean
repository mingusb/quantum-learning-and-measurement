import LearnBridgeDarkAssessment

/-!
# A finite hard cap and one success event for all controlled receiver tests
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

def toleranceAt (T : Tuning M G) (ι : Type) [Fintype ι] (s β A : ℝ) (j : ℕ) :=
  inflate β (risk T ι s A j)

def ratio (T : Tuning M G) (ι : Type) [Fintype ι] (s β A : ℝ) (j : ℕ) :=
  amplification ι M G s A (toleranceAt T ι s β A j) (2*j)

def provision (β : ℝ) := inflate β (expense d₀.tune ι s) *
  gross d₀.device s d₀.δ d₀.J d₀.r

def limit (β : ℝ) := taps d₀.device (d₀.provision β)

def over (N : ℕ) (w : d₀.Draw) := N < d₀.total w.1 w.2.1 w.2.2

def answer (β : ℝ) (N : ℕ) (w : d₀.Draw) : Model ι M s :=
  if d₀.over N w then blank ι d₀.mass s
  else d₀.fit (toleranceAt d₀.tune ι s β d₀.A d₀.j) w.1 w.2.1 w.2.2

theorem limit_event (hp : Moment P s) (hb : 0 < β)
    (hn : d₀.provision β ≤ N * d₀.device.κ) :
    (d₀.prob P).avg (fun w => mark (d₀.Good P w.1 ∧ d₀.over N w)) ≤ β/3 := by
  refine estimate_event _ hb (expense_pos d₀.tune ι d₀.mass d₀.power.positive)
    (gross_pos d₀.device s d₀.layout.frame.accuracy d₀.J d₀.r)
    (fun _ => mul_nonneg (mark_pos _) (mul_nonneg d₀.device.contrast.le (Nat.cast_nonneg _)))
    ?_ (d₀.bill_bound hp)
  rintro w ⟨h₁,h₂⟩
  rw [mark_yes h₁,one_mul,mul_comm d₀.device.κ]
  exact hn.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt h₂))
    d₀.device.contrast.le)

theorem loss_event (hp : Moment P s) (hb : 0 < β) :
    (d₀.prob P).avg (fun w => mark (d₀.Good P w.1 ∧
      toleranceAt d₀.tune ι s β d₀.A d₀.j * d₀.δ^(2*d₀.j) < d₀.countLoss P w)) ≤ β/3 := by
  refine estimate_event _ hb (risk_pos d₀.tune ι d₀.mass d₀.threshold d₀.power)
    (pow_pos d₀.layout.frame.accuracy _) (fun _ => mul_nonneg (mark_pos _)
      (loss_nonneg _ _ _ _)) ?_ (d₀.loss_bound hp)
  rintro w ⟨h₁,h₂⟩
  rw [mark_yes h₁,one_mul]
  exact h₂.le

theorem guarantee (hp : Moment P s) (hb : 0 < β)
    (hA : inflate β (firstRisk d₀.tune ι) ≤ d₀.A) (hn : d₀.provision β ≤ N * d₀.device.κ)
    (he : ratio d₀.tune ι s β d₀.A d₀.j * d₀.δ ≤ ε) :
    (d₀.prob P).avg (fun w =>
      mark (ε < Wick.During.distance G P (d₀.answer β N w).val)) ≤ β := by
  have ha : (d₀.prob P).avg (fun w => mark (¬ d₀.Good P w.1)) ≤ β/3 := by
    rw [prob_avg]
    simp only [Law.const]
    exact d₀.anchor_event hp hb hA
  have hh := add_le_add (add_le_add ha (d₀.limit_event hp hb hn)) (d₀.loss_event hp hb)
  rw [← Law.add,← Law.add] at hh
  refine le_trans ((d₀.prob P).mono ?_) (hh.trans_eq (by ring : β/3 + β/3 + β/3 = β))
  intro w
  by_cases h₁ : d₀.Good P w.1
  swap
  · rw [mark_yes h₁]
    exact (mark_le _).trans ((le_add_of_nonneg_right (mark_pos _)).trans
      (le_add_of_nonneg_right (mark_pos _)))
  by_cases h₂ : d₀.over N w
  · rw [mark_yes (And.intro h₁ h₂)]
    exact (mark_le _).trans ((le_add_of_nonneg_left (mark_pos _)).trans
      (le_add_of_nonneg_right (mark_pos _)))
  by_cases h₃ : toleranceAt d₀.tune ι s β d₀.A d₀.j * d₀.δ^(2*d₀.j) < d₀.countLoss P w
  · rw [mark_yes (And.intro h₁ h₃)]
    exact (mark_le _).trans (le_add_of_nonneg_left (add_nonneg (mark_pos _) (mark_pos _)))
  have hc := inflate_pos hb (risk_pos d₀.tune ι d₀.mass d₀.threshold d₀.power)
  have hg := (d₀.fitted hp hc.le h₁ (y := w.2.1) (z := w.2.2) (le_of_not_gt h₃)).trans he
  rw [answer,ite_eq_right h₂,toleranceAt,mark_no hg.not_gt]
  exact add_nonneg (add_nonneg (mark_pos _) (mark_pos _)) (mark_pos _)

#print axioms guarantee
#print axioms limit_event

end Board
end Dark
end QuantumLearning.Stationary
