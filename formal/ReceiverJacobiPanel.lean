import ReceiverJacobiRange

/-!
# The Simpson sums of a change in attribution
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


structure Frame where
  a : Mark
  b : Mark
  c : Mark

def Frame.panel (f : Frame) := Panel.mk f.a.x f.b.x f.c.x
def Frame.sample (f : Frame) (v : ℝ) : Sample :=
  ⟨f.panel,f.a.change,f.b.change,f.c.change,v⟩
def Frame.ok (f : Frame) := f.a.support && f.b.support && f.c.support
def Frame.low (f : Frame) := f.a.l + 4*f.b.l + f.c.l
def Frame.high (f : Frame) := f.a.u + 4*f.b.u + f.c.u
def Frame.list (f : Frame) : List Mark := [f.a,f.b,f.c]

def series (v : ℝ) (fs : List Frame) := fs.map fun f => f.sample v
def experiment (v : ℝ) (ls : List (List Frame)) := ls.map (series v)
def bottom (fs : List Frame) := (fs.map Frame.low).sum
def ceiling (fs : List Frame) := (fs.map Frame.high).sum

variable {w : Fit} {f : Frame} {fs : List Frame}

theorem read (hw : Window storeFit.center storedRadius w) (h : f.ok = true) (v : ℝ) :
    f.low * unit * reference ≤ delta (directions w (f.sample v).old) (f.sample v) ∧
    delta (directions w (f.sample v).old) (f.sample v) ≤ f.high * unit * reference := by
  simp only [Frame.ok,Bool.and_eq_true] at h
  obtain ⟨ha,hb⟩ := measured hw h.1.1
  obtain ⟨hc,hd⟩ := measured hw h.1.2
  obtain ⟨he,hf⟩ := measured hw h.2
  simp only [Frame.low,Frame.high,Frame.sample,Frame.panel,directions,delta]
  push_cast
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

theorem block_read (hw : Window storeFit.center storedRadius w)
    (h : fs.all Frame.ok = true) (v : ℝ) :
    bottom fs * unit * reference ≤ drift w (series v fs) ∧
    drift w (series v fs) ≤ ceiling fs * unit * reference := by
  induction fs with
  | nil => simp [bottom,ceiling,series,drift]
  | cons f fs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := read hw h.1 v
    obtain ⟨c,d⟩ := ih h.2
    simp only [bottom,ceiling,drift,series,List.map_cons,List.sum_cons,Int.cast_add] at *
    constructor <;> linarith only [a,b,c,d]

theorem flat (ls : List (List Frame)) (v : ℝ) :
    (experiment v ls).flatten = series v ls.flatten :=
  List.map_flatten.symm

end QuantumLearning.Receiver.Robust.Jacobi

#print axioms QuantumLearning.Receiver.Robust.Jacobi.read
#print axioms QuantumLearning.Receiver.Robust.Jacobi.block_read
#print axioms QuantumLearning.Receiver.Robust.Jacobi.flat

