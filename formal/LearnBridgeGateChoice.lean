import LearnBridgeGateDrop

/-!
# Independent reporting only when every stage retains the frequency
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0:ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}
variable {steps : Fin (L+1) → ℕ}

variable {X : Type} [Fintype X]

def decide (B : BinaryDevice) (T : Tuning M G) (v t : ℝ) (V : Feature ι)
    (w : Sheet ι steps) (y : Feature ι) := if final B T v t V w then y else V

theorem decision (B : BinaryDevice) (T : Tuning M G) (v t : ℝ) (V U : Feature ι)
    (w : Sheet ι steps) (H : Law X) (f : X → Feature ι) (p : ℕ) :
    H.avg (fun y => gap (decide B T v t V w (f y)) U ^ p) =
      mark (final B T v t V w) * H.avg (fun y => gap (f y) U ^ p) +
      mark (¬final B T v t V w) * gap V U ^ p := by
  by_cases hh : final B T v t V w <;> simp [decide,hh,mark,Law.const]

def reportCost (ι : Type) [Fintype ι] (C : ℝ) := C * (keepFactor ι + 1) + 1

theorem reportCost_nn (ι : Type) [Fintype ι] (hc : 0 ≤ C) : 0 ≤ reportCost ι C := by
  unfold reportCost keepFactor
  positivity

variable [Nonempty ι]

theorem final_pass (T : Tuning M G) (hb : Valid B t h x N steps)
    (hg : Geometry P n U v h) (V : Feature ι) (p : ℕ) :
    (screen B T P n steps).avg (fun w => mark (final B T v t V w)) * t^p ≤
      keepFactor ι * (t^p / x^2 + t^p * fraction t (gap (target P n) U)) + gap V U ^ p := by
  refine (retained T hb hg V (Fin.last L) (final B T v t V)
    (fun w hw => hw _ (Fin.last L).isLt) p).trans ?_
  rw [div_eq_mul_one_div,mul_comm (t^p) (1/x^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hb.trim.last (pow_nonneg hb.accuracy.le _)) le_rfl)
      (zero_le_one.trans (keepFactor_one ι))) le_rfl

theorem reporting (T : Tuning M G) (hb : Valid B t h x N steps)
    (hg : Geometry P n U v h) (V : Feature ι) (p : ℕ) (hc : 0 ≤ C) (ha : 0 ≤ a) :
    (screen B T P n steps).avg (fun w => mark (final B T v t V w)) * (C*t^p+a) ≤
      reportCost ι C * (t^p / x^2 + t^p * fraction t (gap (target P n) U) + gap V U^p + a) := by
  have ht := hb.accuracy
  have he := gap_nn V U
  have hf := fraction_nonneg ht (gap_nn (target P n) U)
  have hk := zero_le_one.trans (keepFactor_one ι)
  rw [mul_add,mul_left_comm]
  refine (add_le_add (mul_le_mul_of_nonneg_left (final_pass T hb hg V p) hc)
    (mul_le_of_le_one_left ha (Law.upper _ fun _ => mark_le _))).trans ?_
  have hd' : 0 ≤ t^p / x^2 + t^p * fraction t (gap (target P n) U) := by positivity
  generalize t^p / x^2 + t^p * fraction t (gap (target P n) U) = d at hd' ⊢
  have hd : 0 ≤ d := hd'
  rw [reportCost,add_mul _ 1,one_mul]
  rw [mul_assoc C]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hc) (le_add_of_nonneg_left (by positivity))
  rw [add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right ha)) hk)
    ((le_add_of_nonneg_left hd).trans (le_add_of_nonneg_right ha))

#print axioms reporting

end Gate
end Dark
end QuantumLearning.Stationary
