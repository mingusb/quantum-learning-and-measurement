import ReceiverLimitChange

/-!
# A legal final sign with an exactly computed slope on the perturbed waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

def trial (ps : List Pulse) (δ : ℝ) (d : Direction) :=
  whole (ps.map Pulse.entry) d / axisScale +
    d.signal * (allowance δ * (sumMass ps:ℝ) / axisScale^2)

theorem implement (h : p.small = true) (δ : ℝ) :
    ∃ z, ∀ d, rate (0,0) z (p.actual δ) d =
      p.entry.value d / axisScale + d.signal*(allowance δ * (p.mass:ℝ) / axisScale^2) := by
  simp only [Pulse.small,Bool.and_eq_true] at h
  let z : Orientation := ⟨orient p.a h.1.1,orient p.b h.1.2,orient p.c h.2⟩
  refine ⟨z,fun d => ?_⟩
  have hs : shift (0,0) d = d := by simp [shift]
  rw [split_rate,hs]
  have hn : z.rate (p.actual δ).old d = p.entry.value d / axisScale := by
    simp only [z,Orientation.rate,orient,Point.orient_rate,Pulse.actual,Pulse.base,
      Entry.value,Entry.dot,Entry.x,Entry.y,Pulse.entry,Point.coefficient]
    push_cast
    ring
  rw [hn]
  simp only [z,delta,Pulse.actual,projected_power,Pulse.mass]
  push_cast
  ring

theorem trial_program (δ : ℝ) (h : ps.all Pulse.small = true) :
    Program arbitrary (0,0) (field δ ps) (trial ps δ) := by
  induction ps with
  | nil =>
    have he : trial [] δ = fun _ => 0 := by funext d; simp [trial,whole,sumMass]
    rw [he]
    exact .nil
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨z,hz⟩ := implement h.1 δ
    have he : trial (p::ps) δ = fun d => rate (0,0) z (p.actual δ) d + trial ps δ d := by
      funext d
      rw [hz]
      have ht : whole ((p::ps).map Pulse.entry) d = p.entry.value d + whole (ps.map Pulse.entry) d := by
        simp only [whole,Entry.value,List.map_cons,List.sum_cons]
        push_cast
        ring
      unfold trial
      rw [ht]
      simp only [sumMass,List.map_cons,List.sum_cons,Int.cast_add]
      ring
    rw [he]
    exact .cons z trivial (ih h.2)

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.implement
#print axioms QuantumLearning.Receiver.Robust.trial_program

