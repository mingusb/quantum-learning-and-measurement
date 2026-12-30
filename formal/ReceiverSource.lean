import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Two polarizations, three samples per panel and a removable background
-/

noncomputable section
namespace QuantumLearning.Receiver

structure Point where
  x : ℤ
  y : ℤ
  deriving DecidableEq

structure Direction where
  signal : ℝ
  plus : ℝ
  cross : ℝ

def residual (c : Point) : Direction := ⟨1, -(c.x : ℝ), -(c.y : ℝ)⟩

/-- The squared-separation fraction times the unit vector at twice the angle. -/
structure Axis where
  x : ℝ
  y : ℝ
  valid : x^2 + y^2 ≤ 1

structure Panel where
  a : Point
  b : Point
  c : Point
  deriving DecidableEq

structure Orientation where
  a : Axis
  b : Axis
  c : Axis

def Axis.rate (z : Axis) (f : Point) (d : Direction) : ℝ :=
  z.x * (d.signal * f.x + d.plus) + z.y * (d.signal * f.y + d.cross)

def Orientation.rate (z : Orientation) (p : Panel) (d : Direction) : ℝ :=
  z.a.rate p.a d + 4 * z.b.rate p.b d + z.c.rate p.c d

def Point.sq (p c : Point) : ℤ := (p.x-c.x)^2+(p.y-c.y)^2

theorem Axis.bound (z : Axis) (p c : Point) (r : ℕ) (h : p.sq c ≤ (r : ℤ)^2) :
    |z.rate p (residual c)| ≤ r := by
  have he : ((p.x : ℝ) - c.x)^2 + ((p.y : ℝ) - c.y)^2 ≤ (r : ℝ)^2 := by
    unfold Point.sq at h
    exact_mod_cast h
  have hb := mul_le_mul_of_nonneg_right z.valid
    (add_nonneg (sq_nonneg ((p.x : ℝ) - c.x)) (sq_nonneg ((p.y : ℝ) - c.y)))
  apply le_of_sq_le_sq _ (Nat.cast_nonneg r)
  rw [sq_abs]
  simp only [Axis.rate, residual, one_mul, ← sub_eq_add_neg]
  nlinarith only [hb, he, sq_nonneg
    (z.x * ((p.y : ℝ) - c.y) - z.y * ((p.x : ℝ) - c.x))]

structure Radii where
  a : ℕ
  b : ℕ
  c : ℕ

def Radii.total (r : Radii) := r.a + 4 * r.b + r.c

def Radii.covers (r : Radii) (c : Point) (p : Panel) : Bool :=
  decide (p.a.sq c ≤ (r.a : ℤ)^2) &&
  decide (p.b.sq c ≤ (r.b : ℤ)^2) &&
  decide (p.c.sq c ≤ (r.c : ℤ)^2)

theorem Orientation.bound (z : Orientation) {p : Panel} {c : Point}
    {r : Radii} (h : r.covers c p = true) :
    |z.rate p (residual c)| ≤ r.total := by
  simp only [Radii.covers, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha := abs_le.mp (z.a.bound p.a c r.a h.1.1)
  have hb := abs_le.mp (z.b.bound p.b c r.b h.1.2)
  have hc := abs_le.mp (z.c.bound p.c c r.c h.2)
  unfold Orientation.rate Radii.total
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A fixed, unconstrained list of orientations, one for each supplied panel. -/
inductive Response (d : Direction) : List Panel → ℝ → Prop
  | nil : Response d [] 0
  | cons {p : Panel} {ps : List Panel} {y : ℝ}
      (z : Orientation) (tail : Response d ps y) :
      Response d (p :: ps) (z.rate p d + y)

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Axis.bound
#print axioms QuantumLearning.Receiver.Orientation.bound

