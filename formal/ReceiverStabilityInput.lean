import ReceiverFiveBest
import ReceiverSingle

/-!
# A common offset, three arbitrary errors per panel and a known visibility
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

structure Sample where
  old : Panel
  a : Fit
  b : Fit
  c : Fit
  v : ℝ

abbrev Rule := Panel → Orientation → Prop

def arbitrary : Rule := fun _ _ => True

def prescribed (w : Fit) : Rule := fun p z => z = directions w p

def within (ε : ℝ) (x : Fit) := Real.sqrt (x.1^2+x.2^2) ≤ ε

def admissible (ε : ℝ) (p : Sample) :=
  within ε p.a ∧ within ε p.b ∧ within ε p.c ∧ 0 < p.v ∧ p.v ≤ 991/1000

def old (ps : List Sample) := ps.map Sample.old

def grouped (gs : List (List Sample)) := gs.map old

def shift (q : Fit) (d : Direction) : Direction :=
  ⟨d.signal, d.plus + d.signal*q.1, d.cross + d.signal*q.2⟩

def perturbed (p : Point) (q e : Fit) : Fit :=
  (p.x + q.1 + e.1, p.y + q.2 + e.2)

def projection (z : Axis) (f : Fit) (d : Direction) :=
  z.x * (d.signal * f.1 + d.plus) + z.y * (d.signal * f.2 + d.cross)

def correction (z : Axis) (e : Fit) := z.x*e.1 + z.y*e.2

def rate (q : Fit) (z : Orientation) (p : Sample) (d : Direction) :=
  projection z.a (perturbed p.old.a q p.a) d +
    4*projection z.b (perturbed p.old.b q p.b) d +
    projection z.c (perturbed p.old.c q p.c) d

def delta (z : Orientation) (p : Sample) :=
  correction z.a p.a + 4*correction z.b p.b + correction z.c p.c

theorem split_projection (z : Axis) (p : Point) (q e : Fit) (d : Direction) :
    projection z (perturbed p q e) d = z.rate p (shift q d) + d.signal*correction z e := by
  simp only [projection,perturbed,Axis.rate,shift,correction]
  ring

theorem split_rate (q : Fit) (z : Orientation) (p : Sample) (d : Direction) :
    rate q z p d = z.rate p.old (shift q d) + d.signal*delta z p := by
  simp only [rate,split_projection,Orientation.rate,delta]
  ring

theorem rate_error {ε : ℝ} {p : Sample} (h : admissible ε p) (z : Orientation) :
    |delta z p| ≤ 6*ε := by
  have ha : |correction z.a p.a| ≤ ε := (axis_support _ _ _).trans h.1
  have hb : |correction z.b p.b| ≤ ε := (axis_support _ _ _).trans h.2.1
  have hc : |correction z.c p.c| ≤ ε := (axis_support _ _ _).trans h.2.2.1
  rw [abs_le] at ha hb hc
  rw [delta,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.split_projection
#print axioms QuantumLearning.Receiver.Robust.split_rate
#print axioms QuantumLearning.Receiver.Robust.rate_error

