import LearnBridgeDarkScalePrice

/-!
# Pilot and reporting samples in one record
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

structure Issue where
  pre : ℕ
  post : Outcomes pre → ℕ

namespace Issue
variable [Nonempty ι]

abbrev Record (D : Issue) (ι : Type) [Fintype ι] :=
  Σ w : Outcomes D.pre, Data ι (D.post w)

def law (D : Issue) (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) :
    Law (D.Record ι) :=
  joint (iid (coin (pilot B T P n)) D.pre) (fun w => observe B T P n (D.post w))

def guess (D : Issue) (B : BinaryDevice) (T : Tuning M G) (y : D.Record ι) :=
  recover B T y.2

def price (D : Issue) (y : D.Record ι) := D.pre + width ι * D.post y.1

def fixed (k : ℕ) : Issue := ⟨0, fun _ => k⟩

def adaptive (T : Tuning M G) (ι : Type) [Fintype ι] (k : ℕ) : Issue := ⟨k, depth T ι⟩

theorem fixed_avg (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (k : ℕ) (f : Data ι k → ℝ) :
    ((fixed k).law B T P n).avg (fun y => f y.2) = (observe B T P n k).avg f := by
  rw [law,joint_avg]
  exact Law.const (iid (coin (pilot B T P n)) 0) ((observe B T P n k).avg f)

def bill (B : BinaryDevice) (M s δ t : ℝ) (r ℓ : ℕ) :=
  1/t + (B.ρ+haze M ℓ)/t^2 + extra s δ r ℓ

def order (B : BinaryDevice) (T : Tuning M G) (ι : Type) [Fintype ι]
    (s δ t : ℝ) (r ℓ : ℕ) : Issue :=
  if s = 1 ∧ r ≠ 0 then adaptive T ι (taps B (1/t))
  else fixed (taps B (bill B M s δ t r ℓ))

theorem bill_lower (B : BinaryDevice) (hm : 0 ≤ M) (s δ t : ℝ) (r ℓ : ℕ) :
    1/t ≤ bill B M s δ t r ℓ := by
  have := haze_nonneg hm ℓ
  have := B.rho_nonneg
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (B.ρ+haze M ℓ)/t^2)).trans
    (le_add_of_nonneg_right (extra_nonneg _ _ _ _))

theorem fixed_bounds (B : BinaryDevice) (hm : 0 ≤ M) (ht : 0 < t) (hδ : 0 < δ)
    (h : ¬(s = 1 ∧ r ≠ 0)) (ℓ : ℕ) :
    let k := taps B (bill B M s δ t r ℓ)
    1 ≤ k*B.κ*t ∧ B.ρ + haze M ℓ ≤ k*B.κ*t^2 ∧ 1/dyad ℓ s ≤ k*B.κ*δ^2 := by
  have hg := taps_ge B (bill B M s δ t r ℓ)
  refine ⟨(div_le_iff₀ ht).mp ((bill_lower B hm s δ t r ℓ).trans hg),
    (div_le_iff₀ (sq_pos_of_pos ht)).mp (le_trans ?_ hg),
    (div_le_iff₀ (sq_pos_of_pos hδ)).mp (le_trans ?_ hg)⟩
  · exact (le_add_of_nonneg_left (by positivity : 0 ≤ 1/t)).trans
      (le_add_of_nonneg_right (extra_nonneg _ _ _ _))
  have := haze_nonneg hm ℓ
  have := B.rho_nonneg
  rw [bill,extra,ite_eq_right h]
  exact le_add_of_nonneg_left (by positivity)

#print axioms fixed_avg
#print axioms fixed_bounds

end Issue
end Dark
end QuantumLearning.Stationary
