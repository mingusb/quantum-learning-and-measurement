import ReceiverJacobiReport

/-!
# Both descriptions of the alternative waveform give the same instrument
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


def Mark.sum (t : Mark) : Point := ⟨t.x.x+t.d.x,t.x.y+t.d.y⟩
def Frame.sum (f : Frame) : Panel := ⟨f.a.sum,f.b.sum,f.c.sum⟩
def actual := frames.map Frame.sum

theorem axis_value (t : Mark) (z : Axis) (d : Direction) :
    projection z (perturbed t.x common t.change) d = z.rate t.sum d := by
  rw [changed_sample,projection,Axis.rate,Mark.sum]
  push_cast
  rfl

theorem same_phase (f : Frame) (z : Orientation) (v : ℝ) (d : Direction) :
    rate common z (f.sample v) d = z.rate f.sum d := by
  simp only [rate,Frame.sample,Frame.panel,axis_value,Orientation.rate,Frame.sum]

theorem same_setting {fs : List Frame} {v : ℝ} {y : Direction → ℝ} {law : Rule}
    (h : Program law common (series v fs) y) : Settings (fs.map Frame.sum) y := by
  induction fs generalizing y with
  | nil => cases h; exact .nil
  | cons f fs ih =>
    change Program law common (f.sample v :: series v fs) y at h
    cases h with
    | @cons _ _ x z _ ht =>
      simp only [same_phase,List.map_cons]
      exact .cons z (ih ht)

def blocks (ls : List (List Frame)) := experiment (99/100) ls

theorem same_report {ls : List (List Frame)} {f : Direction → ℝ → ℝ} {s : ℝ} {law : Rule}
    (h : Survey law common (blocks ls) f s) :
    Report (ls.flatten.map Frame.sum) f s := by
  generalize e : blocks ls = gs at h
  induction h generalizing ls with
  | done a =>
    exact .done _ _
  | coin ha hb _ _ il ir =>
    exact .coin ha hb (il e) (ir e)
  | @read pre tail y f g r t hn hz _ _ il ir =>
    cases ls with
    | nil => contradiction
    | cons fs ls =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (show series (99/100) fs :: blocks ls = pre::tail from e)
      have hf : fs.map Frame.sum ≠ [] := by
        intro hfs
        have he := List.map_eq_nil_iff.mp hfs
        rw [he] at hn
        exact hn rfl
      have hv : transmission (series (99/100) fs) = visibility (fs.map Frame.sum).length := by
        rw [transmit_const,series,List.length_map,List.length_map]
        intro p hp
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
        rfl
      rw [hv,List.flatten_cons,List.map_append]
      exact .read hf (same_setting hz) (il rfl) (ir rfl)

theorem report {f : Direction → ℝ → ℝ} {s : ℝ} {law : Rule}
    (h : Survey law common source f s) : Report actual f s := by
  have hh := same_report (ls:=split) h
  rw [split_flat] at hh
  exact hh

end QuantumLearning.Receiver.Robust.Jacobi

#print axioms QuantumLearning.Receiver.Robust.Jacobi.axis_value
#print axioms QuantumLearning.Receiver.Robust.Jacobi.same_phase
#print axioms QuantumLearning.Receiver.Robust.Jacobi.same_setting
#print axioms QuantumLearning.Receiver.Robust.Jacobi.same_report
#print axioms QuantumLearning.Receiver.Robust.Jacobi.report

