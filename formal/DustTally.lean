import DustFocusing

/-!
# An integer recursion for the integral of the squared impulse
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

def cost (n p a b c : ℤ) : ℤ :=
  (840*n-420)*p^2 +
  (420*n-280)*(2*p*a) +
  (280*n-210)*(a^2+2*p*b) +
  (210*n-168)*(2*a*b+2*p*c) +
  (168*n-140)*(b^2+2*a*c) +
  (140*n-120)*(2*b*c) +
  (120*n-105)*c^2

def axisCost (n p a b c : ℤ) : ℤ := cost n p (6*a) (-9*a+12*b-3*c) (4*a-8*b+4*c)

def charge (n : ℕ) (z : Point) (p : Panel) : ℤ :=
  axisCost n z.x p.a.x p.b.x p.c.x + axisCost n z.y p.a.y p.b.y p.c.y

def advancePoint (z : Point) (p : Panel) : Point :=
  ⟨z.x+p.a.x+4*p.b.x+p.c.x,z.y+p.a.y+4*p.b.y+p.c.y⟩

def tally : List Panel → Point → ℤ
  | [], _ => 0
  | p::ps,z => charge (ps.length+1) z p + tally ps (advancePoint z p)

def energyInteger : ℤ := 297168167368505101035737740652737017834762312879705324000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem exact_tally : tally template ⟨0,0⟩ = energyInteger := by decide +kernel

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.exact_tally

