import LearnBridgeDarkPhysicalReport

/-!
# Screening with missing data after a stopped stage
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

open Fleet

namespace Sequence

variable {steps : Fin (m₀+1) → ℕ} {U : Feature ι} {w₀ : Sheet ι steps}

def paste (j : ℕ) (v w : Sheet ι steps) : Sheet ι steps :=
  fun i => if i.val < j then v i else w i

omit [Fintype ι] in
theorem paste_zero (v w : Sheet ι steps) : paste 0 v w = w := by
  funext i
  simp [paste]

omit [Fintype ι] in
theorem paste_full (v w : Sheet ι steps) : paste (m₀+1) v w = v := by
  funext i
  simp [paste,i.isLt]

omit [Fintype ι] in
theorem paste_next (i : Fin (m₀+1)) (v w : Sheet ι steps) (x : Data ι (steps i)) :
    paste i.val v (Function.update w i x) =
      paste (i.val+1) (Function.update v i x) w := by
  funext j
  by_cases h : j = i
  · subst j
    simp [paste]
  have hh : j.val ≠ i.val := fun e => h (Fin.ext e)
  have h₁ : j.val < i.val+1 ↔ j.val < i.val := by omega
  simp only [paste,h₁,Function.update_of_ne h]

theorem before (B : BinaryDevice) (T : Tuning M G) (u : ℝ) (U : Feature ι)
    (j : ℕ) (v w : Sheet ι steps) :
    Ready B T u U (paste j v w) j ↔ Ready B T u U v j := by
  constructor
  · intro h i hi
    simpa only [paste,ite_eq_left hi] using h i hi
  intro h i hi
  simpa only [paste,ite_eq_left hi] using h i hi

theorem previous (h : Ready B T u U w₀ j) (hij : k ≤ j) : Ready B T u U w₀ k :=
  fun i hi => h i (hi.trans_le hij)

def debt (B : BinaryDevice) (T : Tuning M G) (u : ℝ) (U : Feature ι)
    (j : ℕ) (w : Sheet ι steps) :=
  ∑ i : Fin (m₀+1), if j ≤ i.val then asked B T u U w i else 0

theorem debt_zero (B : BinaryDevice) (T : Tuning M G) (u : ℝ) (U : Feature ι)
    (w : Sheet ι steps) : debt B T u U 0 w = sweepCost B T u U w := by
  simp [debt,sweepCost]

theorem debt_full (B : BinaryDevice) (T : Tuning M G) (u : ℝ) (U : Feature ι)
    (w : Sheet ι steps) : debt B T u U (m₀+1) w = 0 := by
  exact sum_eq_zero fun i _ => ite_eq_right (not_le.mpr i.isLt)

theorem debt_stopped (h : ¬ Ready B T u U w₀ j) : debt B T u U j w₀ = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases he : j ≤ i.val
  · rw [ite_eq_left he,asked,ite_eq_right (fun hr => h (previous hr he))]
  exact ite_eq_right he

theorem debt_next (i : Fin (m₀+1)) (h : Ready B T u U w₀ i.val) :
    debt B T u U i.val w₀ = width ι * steps i + debt B T u U (i.val+1) w₀ := by
  have he (a : Fin (m₀+1)) : (if i.val ≤ a.val then asked B T u U w₀ a else 0) =
      (if a = i then width ι * steps i else 0) +
      (if i.val+1 ≤ a.val then asked B T u U w₀ a else 0) := by
    by_cases ha : a = i
    · subst a
      simp [asked,h]
    have hx : a.val ≠ i.val := fun e => ha (Fin.ext e)
    simp only [ite_eq_right ha,zero_add,show i.val+1 ≤ a.val ↔ i.val ≤ a.val by omega]
  simp only [debt,he,sum_add_distrib]
  simp

#print axioms debt_next
#print axioms debt_stopped

end Sequence
end Dark
end QuantumLearning.Stationary
