import ReceiverCoupledTest

/-!
# Allow the single readout to optimize every orientation on the changed waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

def speed (w : Fit) (p : Sample) :=
  magnitude w p.old.a p.a + 4*magnitude w p.old.b p.b + magnitude w p.old.c p.c

def free (w : Fit) (ps : List Sample) := (ps.map (speed w)).sum

theorem free_nonneg (w : Fit) (ps : List Sample) : 0 ≤ free w ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact add_nonneg (show 0 ≤ speed w p by unfold speed magnitude; positivity) ih

theorem rate_ceiling (w q : Fit) (p : Sample) (z : Orientation) :
    |rate q z p (shifted w q)| ≤ speed w p := by
  obtain ⟨a,b⟩ := abs_le.mp (projection_bound z.a w q p.old.a p.a)
  obtain ⟨e,f⟩ := abs_le.mp (projection_bound z.b w q p.old.b p.b)
  obtain ⟨g,h⟩ := abs_le.mp (projection_bound z.c w q p.old.c p.c)
  rw [abs_le,rate,speed]
  constructor <;> linarith only [a,b,e,f,g,h]

theorem free_ceiling (w : Fit) {y : Direction → ℝ} (h : Program law q ps y) :
    |y (shifted w q)| ≤ free w ps := by
  induction h with
  | nil => simp [free]
  | @cons p ps y z _ _ ih =>
    exact (abs_add_le _ _).trans (add_le_add (rate_ceiling w q p z) ih)

theorem free_best (w q : Fit) (hp : permitted ε ps) :
    best (Survey arbitrary q [ps]) singleTiming.fit ≤ (transmission ps * free w ps)^2 := by
  apply Ceiling.best_le _ (sq_nonneg _)
  let B := fun ps => transmission ps * free w ps
  have he : charge B [ps] = (transmission ps * free w ps)^2 := by simp [B,charge]
  rw [← he]
  apply Survey.ceiling (shifted w q) rfl
  intro us hu y hy
  rw [List.mem_singleton] at hu
  subst us
  rw [abs_mul,abs_of_pos (transmission_pos hp)]
  exact mul_le_mul_of_nonneg_left (free_ceiling w hy) (transmission_pos hp).le

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.free_nonneg
#print axioms QuantumLearning.Receiver.Robust.rate_ceiling
#print axioms QuantumLearning.Receiver.Robust.free_ceiling
#print axioms QuantumLearning.Receiver.Robust.free_best

