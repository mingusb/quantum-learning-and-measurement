import ReceiverStabilityNoise

/-!
# Retaining the nominal orientation at every one of the three sample times
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

def drift (w : Fit) (ps : List Sample) := (ps.map fun p => delta (directions w p.old) p).sum

def adjusted (w q : Fit) (ps : List Sample) (d : Direction) :=
  alignedRate w (shift q d) (old ps) + d.signal * drift w ps

def offset (w : Fit) (gs : List (List Sample)) :=
  (gs.map fun ps => original w ps * (visibility ps.length * drift w ps)).sum

def slope (w q : Fit) (gs : List (List Sample)) (d : Direction) :=
  influence w (shift q d) (grouped gs) + d.signal * offset w gs

theorem retained (w q : Fit) (ps : List Sample) :
    Program (prescribed w) q ps (adjusted w q ps) := by
  induction ps with
  | nil =>
    have he : adjusted w q [] = fun _ => 0 := by
      funext d
      simp [adjusted,alignedRate,drift,old]
    rw [he]
    exact .nil
  | cons p ps ih =>
    have he : adjusted w q (p::ps) = fun d =>
        rate q (directions w p.old) p d + adjusted w q ps d := by
      funext d
      simp only [adjusted,drift,old,alignedRate,responseAt,List.map_cons,List.sum_cons,
        split_rate]
      ring
    rw [he]
    exact .cons _ rfl ih

theorem drift_bound (w : Fit) (h : permitted ε ps) :
    |drift w ps| ≤ (ps.length:ℝ)*(6*ε) := by
  induction ps with
  | nil => simp [drift]
  | cons p ps ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,drift,List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans ((add_le_add (rate_error (h p List.mem_cons_self) _)
      (ih (permitted_tail h))).trans_eq (by ring))

theorem slope_step (w q : Fit) (d : Direction) (ps : List Sample) (h : permitted ε ps)
    (gs : List (List Sample)) :
    slope w q (ps::gs) d = coeff w ps * (transmission ps * adjusted w q ps d) +
      slope w q gs d := by
  rw [← mul_assoc,reweight h]
  simp only [slope,offset,grouped,influence,List.map_cons,List.sum_cons,old_length,original,adjusted]
  ring

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.retained
#print axioms QuantumLearning.Receiver.Robust.drift_bound
#print axioms QuantumLearning.Receiver.Robust.slope_step

