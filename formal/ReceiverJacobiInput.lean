import ReceiverLimitWorst

/-!
# An alternative Earth contribution and its common offset
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


def bias : Point := ⟨290906383860449100000000000,46357795557935731000000000⟩
def common : Fit := (bias.x / 1200, bias.y / 1200)
def countScale : ℤ := 10^15

structure Mark where
  x : Point
  d : Point
  r : ℕ
  l : ℤ
  u : ℤ

def Mark.err (t : Mark) : Point :=
  ⟨1200*t.d.x - bias.x, 1200*t.d.y - bias.y⟩

def Mark.change (t : Mark) : Fit := (t.err.x / 1200,t.err.y / 1200)
def Mark.pos (t : Mark) := t.err.dot t.x - t.err.dot storeFit
def Mark.width (t : Mark) := (|t.err.x|+|t.err.y|)*storedRadius
def Mark.a (t : Mark) : ℤ := (t.r-(pad:ℤ))*lowScale
def Mark.b (t : Mark) : ℤ := (t.r+(pad:ℤ))*highScale

def Mark.support (t : Mark) : Bool :=
  covered ⟨0,0,0,0⟩ t.x t.r && decide (pad < t.r) &&
  decide (t.l*t.a ≤ countScale*(t.pos-t.width)) &&
  decide (t.l*t.b ≤ countScale*(t.pos-t.width)) &&
  decide (countScale*(t.pos+t.width) ≤ t.u*t.a) &&
  decide (countScale*(t.pos+t.width) ≤ t.u*t.b)

def Mark.close (t : Mark) : Bool :=
  decide (1200^2*t.d.power*(10^9)^2 < (928978*lowScale)^2) &&
  decide (t.err.power*(10^10)^2 < (224267*lowScale)^2)

def Mark.wide (t : Mark) : Bool :=
  decide ((928977*highScale)^2 < 1200^2*t.d.power*(10^9)^2)
def Mark.high (t : Mark) : Bool :=
  decide ((224266*highScale)^2 < t.err.power*(10^10)^2)

theorem changed_sample (t : Mark) :
    perturbed t.x common t.change = ((t.x.x:ℝ)+t.d.x,(t.x.y:ℝ)+t.d.y) := by
  simp only [perturbed,common,Mark.change,Mark.err,Prod.mk.injEq]
  push_cast
  constructor <;> ring

theorem scale_value : (countScale:ℝ) = 10^15 := by norm_num [countScale]

end QuantumLearning.Receiver.Robust.Jacobi

#print axioms QuantumLearning.Receiver.Robust.Jacobi.changed_sample
#print axioms QuantumLearning.Receiver.Robust.Jacobi.scale_value

