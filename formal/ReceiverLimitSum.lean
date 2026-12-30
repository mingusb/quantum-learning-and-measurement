import ReceiverLimitAngle

/-!
# Adding the signed projections without losing the shared endpoints
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

theorem pulse_charge (hw : Window storeFit.center storedRadius w)
    (hd : 0 ≤ δ) (h : p.valid = true) :
    delta (directions w p.base) (p.actual δ) ≤ allowance δ * ((p.cost:ℝ)/100000) := by
  simp only [Pulse.valid,Bool.and_eq_true] at h
  have ha := signed_charge hw hd h.1.1
  have hb := signed_charge hw hd h.1.2
  have hc := signed_charge hw hd h.2
  simp only [directions,delta,Pulse.base,Pulse.actual,Pulse.cost]
  push_cast
  linarith only [ha,hb,hc]

theorem charge_all (hw : Window storeFit.center storedRadius w)
    (hd : 0 ≤ δ) (h : ps.all Pulse.valid = true) :
    drift w (field δ ps) ≤ allowance δ * ((sumCost ps:ℝ)/100000) := by
  induction ps with
  | nil => simp [drift,field,sumCost]
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have he : drift w (field δ (p::ps)) =
        delta (directions w p.base) (p.actual δ) + drift w (field δ ps) := rfl
    have hs : sumCost (p::ps) = p.cost + sumCost ps := rfl
    rw [he,hs,Int.cast_add]
    exact (add_le_add (pulse_charge hw hd h.1) (ih h.2)).trans_eq (by ring)

theorem valid_small (h : ps.all Pulse.valid = true) : ps.all Pulse.small = true := by
  rw [List.all_eq_true] at h ⊢
  intro p hp
  have hh := h p hp
  simp only [Pulse.valid,Tick.valid,Bool.and_eq_true] at hh
  simp only [Pulse.small,Bool.and_eq_true]
  exact ⟨⟨hh.1.1.1,hh.1.2.1⟩,hh.2.1⟩

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.pulse_charge
#print axioms QuantumLearning.Receiver.Robust.charge_all
#print axioms QuantumLearning.Receiver.Robust.valid_small

