import ResetBridgeFiniteLate

/-!
# Integer checks for the reported settings and both decision formulas
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

/-- Integers encode decimals in units of 10⁻¹⁸. The two saved columns are
independent of the integer witnesses for the four square roots in each expression. -/
structure Row where
  p : ℕ
  a : ℕ
  t : ℕ
  u : ℕ
  reportedLimit : ℕ
  reportedDirect : ℕ
  dLo : ℕ
  dHi : ℕ
  eLo : ℕ
  eHi : ℕ
  lLo : ℕ
  lHi : ℕ
  jLo : ℕ
  jHi : ℕ
  aLo : ℕ
  aHi : ℕ
  bLo : ℕ
  bHi : ℕ

def q : ℕ := 1000000000000000000
def atScale (n : ℕ) := (n:ℝ) / 1000000000000000000

def cost (d p u k s r : ℕ) := d*(p*q+u*k)+s*r*q

def lowerCost (w : Row) := cost 499999999583333333 w.p w.u
  999999995000000000 999999998333333333 w.dLo
def upperCost (w : Row) := cost 499999999583333335 w.p w.u
  999999995000000005 999999998333333335 w.dHi

def domainOK (w : Row) : Bool :=
  decide (w.a+w.p = q) &&
  decide (w.u+w.t = q) &&
  decide (5000000000*w.t ≤ w.a*q) &&
  decide (5000000000*w.u ≤ w.p*q)

def insideOK (w : Row) : Bool :=
  decide (w.dLo^2*q^2+499999999583333333*w.u*(5000000000*w.u) ≤ 499999999583333333*w.u*(2*w.p*q)) &&
  decide (499999999583333335*w.u*(2*w.p*q) ≤ w.dHi^2*q^2+499999999583333335*w.u*(4999999995*w.u))

def earlyOK (w : Row) : Bool :=
  decide (w.eLo^2*q^4+999999980000000000^2*499999999583333333*w.t*(5000000000*w.t) ≤ w.a^2*1999999986666666666^2*q^2+999999980000000000^2*499999999583333333*w.t*(2*w.a*q)) &&
  decide (w.a^2*1999999986666666700^2*q^2+999999980000000068^2*499999999583333335*w.t*(2*w.a*q) ≤ w.eHi^2*q^4+999999980000000068^2*499999999583333335*w.t*(4999999995*w.t))

def lateOK (w : Row) : Bool :=
  decide (10000000000 * upperCost w ≤ w.p*q^3) &&
  decide (w.lLo^2*q^7+999999995000000000^2*lowerCost w*(10000000000*upperCost w) ≤ w.p^2*999999998333333333^2*q^5+999999995000000000^2*lowerCost w*(2*w.p*q^3)) &&
  decide (w.p^2*999999998333333335^2*q^5+999999995000000005^2*upperCost w*(2*w.p*q^3) ≤ w.lHi^2*q^7+999999995000000005^2*upperCost w*(10000000000*lowerCost w))

def limitOK (w : Row) : Bool :=
  decide (w.jLo^2 ≤ w.p*w.u) &&
  decide (w.p*w.u ≤ w.jHi^2) &&
  decide (w.aLo^2 ≤ 4*w.a^2+w.a*w.t) &&
  decide (4*w.a^2+w.a*w.t ≤ w.aHi^2) &&
  decide (w.bLo^2 ≤ w.p^2+w.p*(w.p+w.u+2*w.jLo)) &&
  decide (w.p^2+w.p*(w.p+w.u+2*w.jHi) ≤ w.bHi^2)

def columnsOK (w : Row) : Bool :=
  decide (w.reportedLimit ≤ w.aLo+w.bLo+600) &&
  decide (w.aHi+w.bHi ≤ w.reportedLimit+600) &&
  decide (w.reportedDirect ≤ w.eLo+w.lLo+1200) &&
  decide (w.eHi+w.lHi ≤ w.reportedDirect+1200) &&
  decide (w.reportedDirect ≤ w.reportedLimit) &&
  decide (w.reportedLimit ≤ w.reportedDirect+23683058300)

def gapOK (w : Row) : Bool :=
  decide (w.eHi+w.lHi ≤ w.aLo+w.bLo) &&
  decide (w.aHi+w.bHi ≤ w.eLo+w.lLo+23683059170)

def restOK (w : Row) : Bool :=
  decide (w.aHi+w.bHi ≤ w.eLo+w.lLo+23676200000)

def peakOK (w : Row) : Bool :=
  decide (w.p = 280000000000000000) &&
  decide (w.t = 0) &&
  decide (w.eHi+w.lHi+23683059136 ≤ w.aLo+w.bLo) &&
  decide (w.reportedDirect+23683058300 = w.reportedLimit)

def pass (w : Row) : Bool :=
  domainOK w && insideOK w && earlyOK w && lateOK w && limitOK w &&
    columnsOK w && gapOK w && (restOK w || peakOK w)

lemma scaled_nonneg (n : ℕ) : 0 ≤ atScale n := by unfold atScale; positivity

end QuantumLearning.GatePair.Three.FiniteTest

#print axioms QuantumLearning.GatePair.Three.FiniteTest.scaled_nonneg

