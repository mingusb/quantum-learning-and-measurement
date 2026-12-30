import ReceiverWindow
import ReceiverVectors

/-!
# Exact lower quadratics and their integer tangents
-/

noncomputable section
namespace QuantumLearning.Receiver

structure Term where
  rows : List Entry
  weight : ℕ

def Term.X (t : Term) : ℤ := -(t.rows.map Entry.x).sum
def Term.Y (t : Term) : ℤ := -(t.rows.map Entry.y).sum
def Term.S (t : Term) (a : Point) : ℤ := (t.rows.map Entry.dot).sum + t.X*a.x + t.Y*a.y

def Term.height (a : Point) (t : Term) : ℤ := t.weight*(t.S a)^2
def Term.gradX (a : Point) (t : Term) : ℤ := 2*t.weight*(t.S a)*t.X
def Term.gradY (a : Point) (t : Term) : ℤ := 2*t.weight*(t.S a)*t.Y

def Term.form (w : Fit) (t : Term) : ℝ := t.weight*(whole t.rows (probe w))^2

def quadratic (ts : List Term) (w : Fit) := (ts.map (Term.form w)).sum
def height (ts : List Term) (a : Point) := (ts.map (Term.height a)).sum
def gradX (ts : List Term) (a : Point) := (ts.map (Term.gradX a)).sum
def gradY (ts : List Term) (a : Point) := (ts.map (Term.gradY a)).sum

theorem Term.displacement (a : Point) (w : Fit) (t : Term) :
    whole t.rows (probe w) = (t.S a:ℝ) + t.X * (w.1-a.x) + t.Y * (w.2-a.y) := by
  simp only [whole,probe,Term.S,Term.X,Term.Y]
  push_cast
  ring

theorem Term.tangent (a : Point) (w : Fit) (t : Term) :
    (height a t : ℝ) + gradX a t * (w.1-a.x) + gradY a t * (w.2-a.y) ≤ form w t := by
  rw [height,gradX,gradY,form,displacement a w t]
  push_cast
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) t.weight)
    (sq_nonneg ((t.X:ℝ)*(w.1-a.x) + t.Y*(w.2-a.y)))
  linarith only [h]

theorem tangent (ts : List Term) (a : Point) (w : Fit) :
    (height ts a:ℝ) + gradX ts a * (w.1-a.x) + gradY ts a * (w.2-a.y) ≤ quadratic ts w := by
  induction ts with
  | nil => simp [height,gradX,gradY,quadratic]
  | cons t ts ih =>
    simp only [height,gradX,gradY,quadratic,List.map_cons,List.sum_cons,Int.cast_add] at ih ⊢
    linarith only [t.tangent a w,ih]

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Term.displacement
#print axioms QuantumLearning.Receiver.Term.tangent
#print axioms QuantumLearning.Receiver.tangent

