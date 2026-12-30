import LearnBridgeSpinClock

/-!
# Finite random choices of deterministic operations
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
namespace Spin
open Probe Volterra Joint

variable {l b r t : ℝ} {j : Fin 3} {g : Choice}

inductive Sweep (X : Type) where
  | fixed (x : X)
  | fair (P Q : Sweep X)
  | draw (w : Lottery Choice) (next : Choice → Sweep X)

namespace Sweep
variable {X Y : Type}

def avg (f : X → ℝ) : Sweep X → ℝ
  | .fixed x => f x
  | .fair P Q => (avg f P + avg f Q)/2
  | .draw w next => w.average (fun c => avg f (next c))

def bind (f : X → Sweep Y) : Sweep X → Sweep Y
  | .fixed x => f x
  | .fair P Q => .fair (bind f P) (bind f Q)
  | .draw w next => .draw w (fun c => bind f (next c))

theorem avg_bind (P : Sweep X) (f : X → Sweep Y) (g : Y → ℝ) :
    (P.bind f).avg g = P.avg (fun x => (f x).avg g) := by
  induction P with
  | fixed x => rfl
  | fair P Q hp hq => rw [bind,avg,hp,hq,avg]
  | draw w next ih => simp only [bind,avg,ih]

theorem avg_add (P : Sweep X) (f g : X → ℝ) :
    P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  induction P with
  | fixed x => rfl
  | fair P Q hp hq => rw [avg,hp,hq,avg,avg]; ring
  | draw w next ih => simp only [avg,ih,w.add]

theorem avg_bound (P : Sweep X) {f g : X → ℝ} {d : ℝ}
    (h : ∀ x, |f x-g x| ≤ d) : |P.avg f - P.avg g| ≤ d := by
  induction P with
  | fixed x => exact h x
  | fair P Q hp hq =>
    rw [avg,avg,abs_le]
    rw [abs_le] at hp hq
    constructor <;> linarith
  | draw w next ih =>
    simpa only [avg,Real.norm_eq_abs] using w.norm_sub
      (f := fun c => (next c).avg f) (g := fun c => (next c).avg g)
      (c := d) (fun c => by rw [Real.norm_eq_abs]; exact ih c)

#print axioms avg_bind
#print axioms avg_bound

end Sweep
end Spin
end QuantumLearning.Control
