import ReceiverCoupledWide

/-!
# A single waveform for testing the limit of the five-sign rule
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def unitScale : ℕ := 1607756098248303380601130235483
def axisScale : ℝ := unitScale

structure Tick where
  x : Point
  z : Point
  up : Bool
  d : ℕ

structure Pulse where
  a : Tick
  b : Tick
  c : Tick

def Tick.pm (t : Tick) : ℤ := if t.up then 1 else -1
def Tick.pow (t : Tick) : ℤ := t.pm*t.z.power
def Tick.cost (t : Tick) : ℤ := if t.up then 100000 else -99999
def Tick.change (t : Tick) (δ : ℝ) : Fit :=
  (allowance δ * (t.pm:ℝ) * (t.z.x/axisScale),
    allowance δ * (t.pm:ℝ) * (t.z.y/axisScale))

def Pulse.base (p : Pulse) : Panel := ⟨p.a.x,p.b.x,p.c.x⟩
def Pulse.entry (p : Pulse) : Entry := ⟨p.base,⟨p.a.z,p.b.z,p.c.z⟩⟩
def Pulse.actual (δ : ℝ) (p : Pulse) : Sample :=
  ⟨p.base,p.a.change δ,p.b.change δ,p.c.change δ,991/1000⟩
def Pulse.mass (p : Pulse) : ℤ := p.a.pow + 4*p.b.pow + p.c.pow
def Pulse.cost (p : Pulse) : ℤ := p.a.cost + 4*p.b.cost + p.c.cost

def field (δ : ℝ) (ps : List Pulse) := ps.map (Pulse.actual δ)
def applied (δ : ℝ) (xs : List (List Pulse)) := xs.map (field δ)
def sumMass (ps : List Pulse) := (ps.map Pulse.mass).sum
def sumCost (ps : List Pulse) := (ps.map Pulse.cost).sum

def Tick.small (t : Tick) : Bool := decide (t.z.power ≤ unitScale^2)
def Pulse.small (p : Pulse) : Bool := p.a.small && p.b.small && p.c.small

variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

theorem axisScale_pos : 0 < axisScale := by norm_num [axisScale,unitScale]

theorem Tick.power (h : t.small = true) : (t.z.power:ℝ) ≤ axisScale^2 := by
  rw [small,decide_eq_true_eq] at h
  unfold axisScale
  exact_mod_cast h

def orient (t : Tick) (h : t.small = true) : Axis :=
  t.z.orient axisScale axisScale_pos (Tick.power h)

theorem flat_field (δ : ℝ) (xs : List (List Pulse)) :
    (applied δ xs).flatten = field δ xs.flatten := List.map_flatten.symm

theorem field_old (δ : ℝ) (ps : List Pulse) :
    old (field δ ps) = ps.map Pulse.base := by
  simp [old,field,Function.comp_def,Pulse.actual]

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.axisScale_pos
#print axioms QuantumLearning.Receiver.Robust.Tick.power
#print axioms QuantumLearning.Receiver.Robust.flat_field
#print axioms QuantumLearning.Receiver.Robust.field_old

