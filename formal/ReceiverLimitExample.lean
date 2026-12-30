import ReceiverLimitVariance

/-!
# The example uses one vector at each distinct time
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

set_option maxHeartbeats 6000000

def Nsig : ℕ := 2962752324549067799734003421450723343886419210711818000000
def signedPower : ℤ := 258482990913201581894420882182188931312725950584671697862340500

def positive (t : ℕ) : Bool := decide (92 ≤ t ∧ t ≤ 308)

def makePulse (i : ℕ) (input : Cell × Panel) : Pulse :=
  let (e,v) := input
  ⟨⟨e.data.a,v.a,positive (2*i),e.rad.a⟩,
    ⟨e.data.b,v.b,positive (2*i+1),e.rad.b⟩,
    ⟨e.data.c,v.c,positive (2*i+2),e.rad.c⟩⟩

def points := List.zipWith makePulse (List.range 200) (storeTable.zip singleVectors)

def parts := [points.take 46, (points.drop 46).take 38, (points.drop 84).take 33,
  (points.drop 117).take 37, points.drop 154]

def tied : List Pulse → Bool
  | [] => true
  | [_] => true
  | p::q::ps =>
    decide (p.c.x = q.a.x) && decide (p.c.z = q.a.z) && decide (p.c.up = q.a.up) && tied (q::ps)

theorem point_ticks : points.length = 200 := by decide +kernel
theorem point_valid : points.all Pulse.valid = true := by decide +kernel
theorem point_tied : tied points = true := by decide +kernel
theorem point_centered : centered (points.map Pulse.entry) Nsig = true := by decide +kernel
theorem point_mass : sumMass points = signedPower := by decide +kernel
theorem point_count : counted rows parts = true := by decide +kernel
theorem point_old : points.map Pulse.base = template := by decide +kernel
theorem point_boundaries : parts.map List.length = [46,38,33,37,46] := by decide +kernel

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.point_ticks
#print axioms QuantumLearning.Receiver.Robust.point_valid
#print axioms QuantumLearning.Receiver.Robust.point_tied
#print axioms QuantumLearning.Receiver.Robust.point_centered
#print axioms QuantumLearning.Receiver.Robust.point_mass
#print axioms QuantumLearning.Receiver.Robust.point_count
#print axioms QuantumLearning.Receiver.Robust.point_old
#print axioms QuantumLearning.Receiver.Robust.point_boundaries

