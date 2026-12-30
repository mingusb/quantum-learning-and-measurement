import ReceiverDecisionDriftInteger

/-!
# A pair of free coefficients for each included time dependence
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


open scoped ComplexConjugate

structure Four (A : Type) where
  c : A
  l : A
  q : A
  f : A

def allZero : Four Point := ⟨zero,zero,zero,zero⟩
def image (p : Four Point) : Four ℂ := ⟨coord p.c,coord p.l,coord p.q,coord p.f⟩
def add (p r : Four Point) : Four Point :=
  ⟨plus p.c r.c, plus p.l r.l, plus p.q r.q, plus p.f r.f⟩
def mult (p : Point) (b : Four Point) : Four Point :=
  ⟨times p b.c, times p b.l, times p b.q, times p b.f⟩
def eval (p : Four Point) (z : Four ℂ) : ℂ :=
  coord p.c * z.c + coord p.l * z.l + coord p.q * z.q + coord p.f * z.f
def calcI (p r : Four Point) : Point :=
  plus (plus (plus (times p.c r.c) (times p.l r.l)) (times p.q r.q)) (times p.f r.f)
def trial (r : Four Point) (d : ℕ) : Four ℂ :=
  ⟨coord r.c/d,coord r.l/d,coord r.q/d,coord r.f/d⟩

theorem eval_zero (z : Four ℂ) : eval allZero z = 0 := by
  simp [eval,allZero]

theorem eval_add (p r : Four Point) (z : Four ℂ) :
    eval (add p r) z = eval p z + eval r z := by
  simp only [add,eval,coord_plus]
  ring

theorem eval_mul (s : Point) (p : Four Point) (z : Four ℂ) :
    eval (mult s p) z = coord s * eval p z := by
  simp only [mult,eval,coord_times]
  ring

theorem eval_trial (p r : Four Point) (d : ℕ) (hd : 0 < d) :
    coord (calcI p r) = d * eval p (trial r d) := by
  have hu : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [eval,trial,calcI,coord_times,coord_plus]
  field_simp

end QuantumLearning.Receiver.Decision.Drift

#print axioms QuantumLearning.Receiver.Decision.Drift.eval_zero
#print axioms QuantumLearning.Receiver.Decision.Drift.eval_add
#print axioms QuantumLearning.Receiver.Decision.Drift.eval_mul
#print axioms QuantumLearning.Receiver.Decision.Drift.eval_trial

