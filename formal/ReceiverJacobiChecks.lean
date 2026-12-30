import ReceiverJacobiData

/-!
# Integer tests for the change of waveform and its projection
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


set_option maxHeartbeats 13000000
def marks := frames.flatMap Frame.list

def centered (fs : List Frame) : Bool :=
  decide ((fs.map fun f => f.a.d.x + 4*f.b.d.x + f.c.d.x).sum = bias.x) &&
  decide ((fs.map fun f => f.a.d.y + 4*f.b.d.y + f.c.d.y).sum = bias.y)

def shared : List Frame → Bool
  | [] => true
  | [_] => true
  | f::g::fs => decide (f.c.x = g.a.x) && decide (f.c.d = g.a.d) && shared (g::fs)

theorem window_ok : acceptedAll limits split = true := by decide +kernel
theorem close_all : marks.all Mark.close = true := by decide +kernel
theorem wide_some : marks.any Mark.wide = true := by decide +kernel
theorem high_some : marks.any Mark.high = true := by decide +kernel
theorem shared_all : shared frames = true := by decide +kernel
theorem centered_all : centered frames = true := by decide +kernel

end QuantumLearning.Receiver.Robust.Jacobi

#print axioms QuantumLearning.Receiver.Robust.Jacobi.window_ok
#print axioms QuantumLearning.Receiver.Robust.Jacobi.close_all
#print axioms QuantumLearning.Receiver.Robust.Jacobi.wide_some
#print axioms QuantumLearning.Receiver.Robust.Jacobi.high_some
#print axioms QuantumLearning.Receiver.Robust.Jacobi.shared_all
#print axioms QuantumLearning.Receiver.Robust.Jacobi.centered_all

