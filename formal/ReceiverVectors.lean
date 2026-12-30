import ReceiverSource

/-!
# A common scale for three control vectors and their linear responses
-/

noncomputable section
namespace QuantumLearning.Receiver

def Point.power (z : Point) : ℕ := z.x.natAbs^2 + z.y.natAbs^2

def Point.dot (z p : Point) : ℤ := z.x*p.x + z.y*p.y

def Point.coefficient (z p : Point) (d : Direction) : ℝ :=
  z.dot p * d.signal + z.x * d.plus + z.y * d.cross

theorem Point.power_eq (z : Point) :
    (z.power : ℝ) = (z.x : ℝ)^2 + (z.y : ℝ)^2 := by
  simp [Point.power, sq_abs]

def Point.orient (z : Point) (r : ℝ) (hr : 0 < r) (hz : (z.power : ℝ) ≤ r^2) : Axis where
  x := z.x / r
  y := z.y / r
  valid := by
    rw [div_pow,div_pow,← add_div,← Point.power_eq]
    exact (div_le_one (pow_pos hr 2)).mpr hz

theorem Point.orient_rate (z p : Point) (d : Direction)
    {r : ℝ} (hr : 0 < r) (hz : (z.power : ℝ) ≤ r^2) :
    (z.orient r hr hz).rate p d = z.coefficient p d / r := by
  simp only [Point.orient,Axis.rate,Point.coefficient,Point.dot]
  push_cast
  ring

structure Entry where
  input : Panel
  control : Panel

def Entry.effort (e : Entry) : ℕ :=
  max e.control.a.power (max e.control.b.power e.control.c.power)
def Entry.x (e : Entry) := e.control.a.x + 4*e.control.b.x + e.control.c.x
def Entry.y (e : Entry) := e.control.a.y + 4*e.control.b.y + e.control.c.y
def Entry.dot (e : Entry) :=
  e.control.a.dot e.input.a + 4*e.control.b.dot e.input.b + e.control.c.dot e.input.c

def Entry.value (e : Entry) (d : Direction) : ℝ :=
  e.dot * d.signal + e.x * d.plus + e.y * d.cross

theorem Entry.orientations (e : Entry) {r : ℝ} (hr : 0 < r) (hz : (e.effort : ℝ) ≤ r^2) :
    ∃ z : Orientation, ∀ d, z.rate e.input d = e.value d / r := by
  rw [Entry.effort,Nat.cast_max,Nat.cast_max,max_le_iff,max_le_iff] at hz
  refine ⟨⟨e.control.a.orient r hr hz.1, e.control.b.orient r hr hz.2.1,
    e.control.c.orient r hr hz.2.2⟩, fun d => ?_⟩
  simp only [Orientation.rate,Point.orient_rate,Entry.value,Entry.dot,Entry.x,Entry.y,
    Point.coefficient]
  push_cast
  ring

def whole (es : List Entry) (d : Direction) : ℝ :=
  ((es.map Entry.dot).sum : ℝ) * d.signal + ((es.map Entry.x).sum : ℝ) * d.plus +
    ((es.map Entry.y).sum : ℝ) * d.cross

theorem whole_eq (es : List Entry) (d : Direction) :
    whole es d = (es.map (fun e => e.value d)).sum := by
  induction es with
  | nil => simp [whole]
  | cons e es ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    simp only [whole,List.map_cons,List.sum_cons,Entry.value]
    push_cast
    ring

theorem whole_append (a b : List Entry) (d : Direction) :
    whole (a ++ b) d = whole a d + whole b d := by
  simp only [whole_eq,List.map_append,List.sum_append]

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Point.power_eq
#print axioms QuantumLearning.Receiver.Point.orient_rate
#print axioms QuantumLearning.Receiver.Entry.orientations
#print axioms QuantumLearning.Receiver.whole_eq
#print axioms QuantumLearning.Receiver.whole_append

