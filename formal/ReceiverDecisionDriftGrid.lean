import ReceiverDecisionDriftCheck

/-!
# Simpson weights at three spacings on the same 100,000 second record
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


structure Reading where
  e : Point
  f : Point
  r : ℕ

def sample (step : ℕ) (v : Reading × ℕ) : Sample :=
  let i := v.2
  let w := if i == 0 || i == 400 then 1 else if i / step % 2 == 1 then 4 else 2
  ⟨w, (i:ℤ)-200, v.1.e, v.1.f, v.1.r⟩

def grid (step : ℕ) (xs : List Reading) : List Sample :=
  (xs.zipIdx.filter fun v => v.2 % step == 0).map (sample step)

def pairP (a : Point) : ℤ × ℤ := (a.x,a.y)
def knots (ps : List Panel) : List (ℤ × ℤ) :=
  ps.flatMap fun p => [pairP p.a,pairP p.b,pairP p.c]

def expanded : List Reading → List (ℤ × ℤ)
  | x::y::z::xs => pairP x.e :: pairP y.e :: pairP z.e :: expanded (z::xs)
  | _ => []

theorem known_cost (xs : List Sample) (z : Four ℂ) : cost knownOnly xs z = base xs := by
  simp [cost,base,residual,eval,basis,knownOnly]

theorem known_bracket {xs : List Sample} (h : 0 < base xs) :
    Bracket knownOnly xs places places := by
  have hp : frac places = 1 := by norm_num [frac,places]
  refine ⟨h,fun z => ?_,image allZero,?_⟩ <;> simp [hp,known_cost]

end QuantumLearning.Receiver.Decision.Drift

#print axioms QuantumLearning.Receiver.Decision.Drift.known_cost
#print axioms QuantumLearning.Receiver.Decision.Drift.known_bracket

