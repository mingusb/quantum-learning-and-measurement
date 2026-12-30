import DustMoment

/-!
# The seven two-polarization fields at a common sequence of epochs
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

/-- Each coordinate is expressed in units of 10⁻⁷⁰ s⁻². The three
integer radii are witnesses, checked independently against both entries. -/
structure Row where
  planet : Point
  resolved : Point
  coarse : Point
  forces : Point
  orbit : Point
  lunar : Point
  jacobi : Point
  rEarth : ℕ
  rPlanet : ℕ
  rResolved : ℕ

def plus (p q : Point) : Point := ⟨p.x+q.x,p.y+q.y⟩
def minus (p q : Point) : Point := ⟨p.x-q.x,p.y-q.y⟩
def Row.earth (e : Row) : Point := plus e.orbit e.lunar
def Row.orbitDelta (e : Row) : Point := minus e.jacobi e.orbit
def Row.coarseDelta (e : Row) : Point := minus e.coarse e.resolved
def Row.forceDelta (e : Row) : Point := minus e.forces e.resolved

def power (p : Point) : ℤ := p.x*p.x + p.y*p.y
def sumPower (f : Row → Point) (xs : List Row) : ℤ := (xs.map fun x => power (f x)).sum

def conversion : ℝ := 10^70
def physical (p : Point) := pair p / (conversion : ℂ)
def rms (f : Row → Point) (xs : List Row) : ℝ :=
  Real.sqrt (((xs.map fun x => ‖physical (f x)‖^2).sum) / xs.length)

theorem power_physical (p : Point) :
    ‖physical p‖^2 = (power p:ℝ)/conversion^2 := by
  rw [physical,norm_div,div_pow,pair_squared,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp [power,sq]

theorem sum_power (f : Row → Point) (xs : List Row) :
    (xs.map fun x => ‖physical (f x)‖^2).sum = (sumPower f xs:ℝ)/conversion^2 := by
  induction xs with
  | nil => simp [sumPower]
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,ih,power_physical]
    simp [sumPower,add_div]

theorem rms_eq (f : Row → Point) (xs : List Row) :
    rms f xs = Real.sqrt (((sumPower f xs:ℝ)/conversion^2) / xs.length) := by
  rw [rms,sum_power]

theorem same_lunar (e : Row) :
    physical (plus e.jacobi e.lunar) - physical e.earth = physical e.orbitDelta := by
  rw [physical,physical,physical,← sub_div]
  congr 1
  simp only [Row.earth,Row.orbitDelta,plus,minus,pair,Int.cast_add,Int.cast_sub]
  ring

def panels : List Point → List Panel
  | a :: b :: c :: xs => ⟨a,b,c⟩ :: panels (c::xs)
  | _ => []

end QuantumLearning.Receiver.Grain.Field.Samples

#print axioms QuantumLearning.Receiver.Grain.Field.Samples.power_physical
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.sum_power
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.rms_eq
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.same_lunar

