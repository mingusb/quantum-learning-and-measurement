import LearnBridgePlanRemainder

/-!
# Stopping and refreshing around the projected estimate
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Plan
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}
open Fleet

variable {r m₀ : ℕ}
open Sequence


variable {steps : Fin (m₀+1) → ℕ} {U : Feature ι} {w₀ : Sheet ι steps}

def tail (B : BinaryDevice) (T : Tuning M G) (n : ℤ) (t u : ℝ) (U : Feature ι)
    (j : ℕ) (v : Sheet ι steps) : Eval (Spectrum ι M) Prop :=
  fun P f => (screen B T P n steps).avg fun w =>
    f (Gate.final B T t u U (paste j v w)) (debt B T t u U j (paste j v w))

theorem tail_stopped (n : ℤ) (hj : j ≤ m₀+1) (h : ¬ Gate.live B T t u U w₀ j) :
    tail B T n t u U j w₀ = ret False := by
  funext P f
  refine (Law.avg_congr _ (g := fun _ => f False 0) ?_).trans (Law.const _ _)
  intro w
  have hn := mt (before B T t u U j w₀ w).mp h
  have he : ¬ Gate.final B T t u U (paste j w₀ w) := fun h' => hn (previous h' hj)
  rw [debt_stopped hn,eq_false he]

theorem tail_full (B : BinaryDevice) (T : Tuning M G) (n : ℤ) (t u : ℝ) (U : Feature ι)
    (v : Sheet ι steps) :
    tail B T n t u U (m₀+1) v = ret (Gate.final B T t u U v) := by
  funext P f
  simp only [tail,paste_full,debt_full,Law.const,ret]

theorem tail_next (n : ℤ) (i : Fin (m₀+1)) (h : Gate.live B T t u U w₀ i.val) :
    tail B T n t u U i.val w₀ = (fun P f =>
      (observe B T P n (steps i)).avg (fun x =>
        tail B T n t u U (i.val+1) (Function.update w₀ i x) P
          (fun p k => f p (width ι * steps i + k)))) := by
  funext P f
  refine (refresh_if (U := fun j => Data ι (steps j))
    (fun j => observe B T P n (steps j)) i
    (fun w => f (Gate.final B T t u U (paste i.val w₀ w)) (debt B T t u U i.val (paste i.val w₀ w)))
    (fun x w =>
      f (Gate.final B T t u U (paste (i.val+1) (Function.update w₀ i x) w))
        (width ι*steps i + debt B T t u U (i.val+1)
          (paste (i.val+1) (Function.update w₀ i x) w))) ?_).symm
  intro x w
  have hh := (before B T t u U i.val w₀ (Function.update w i x)).mpr h
  rw [debt_next i hh,paste_next]

#print axioms tail_next
#print axioms tail_stopped

end Plan
end Dark
end QuantumLearning.Stationary
