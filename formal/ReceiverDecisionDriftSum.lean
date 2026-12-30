import ReceiverDecisionDriftSample

/-!
# Accumulate signed moments of the dual directions and absolute fit errors
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


open scoped ComplexConjugate

structure Stats where
  ok : Bool
  lo : ℤ
  hi : ℕ
  baseLo : ℕ
  baseHi : ℕ
  moments : Four Point

def empty (b : Bool) : Stats := ⟨b,0,0,0,0,allZero⟩

def tally (p : FitData) (a : Sample) (g : Test) (s : Stats) : Stats :=
  ⟨passes p a g && s.ok,
   (times (scale a.w (starP g.y)) a.e).x + s.lo,
   a.w * g.up + s.hi,
   a.w * a.r + s.baseLo,
   a.w * (a.r+1) + s.baseHi,
   add (mult (scale a.w (starP g.y)) (basis p.m a)) s.moments⟩

def run (p : FitData) : List Sample → List Test → Stats
  | [], [] => empty true
  | a :: xs, g :: gs => tally p a g (run p xs gs)
  | _, _ => empty false

def cost (m : Mask) (xs : List Sample) (z : Four ℂ) :=
  (xs.map fun a => (a.w:ℝ)*‖residual m a z‖).sum

def base (xs : List Sample) := (xs.map fun a => (a.w:ℝ)*‖coord a.e‖).sum

theorem step (p : FitData) (a : Sample) (g : Test) (s : Stats) (z : Four ℂ) :
    ((tally p a g s).lo:ℝ) - (eval (tally p a g s).moments z).re =
    (a.w:ℝ) * (conj (coord g.y) * residual p.m a z).re +
    ((s.lo:ℝ) - (eval s.moments z).re) := by
  let t := scale a.w (starP g.y)
  have k : ((times t a.e).x : ℝ) = (coord t * coord a.e).re := by
    rw [← coord_times]
    rfl
  change (((times t a.e).x + s.lo : ℤ):ℝ) - (eval
    (add (mult t (basis p.m a)) s.moments) z).re = _
  rw [Int.cast_add,k,eval_add,eval_mul,Complex.add_re]
  simp only [t,coord_scale,coord_star,residual,mul_sub,← mul_assoc,
    Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im]
  ring

end QuantumLearning.Receiver.Decision.Drift

#print axioms QuantumLearning.Receiver.Decision.Drift.step

