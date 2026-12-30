import StopBridgeSeries

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Coin
open Declared

abbrev E := ℝ × ℝ
abbrev Piece := Bool × Bool

def x : E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
def y : E →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
def g : E →L[ℝ] ℝ := x + y

theorem target (v : E) : g v = v.1 + v.2 := rfl

def pulses (L : ℕ) (h : 0 < L) : Pulses E Piece where
  phase i := if i.1 then x else y
  n i := if i.2 then L else 1
  positive i := by split; exact h; decide

def path (L : ℕ) (i : Bool) : List Piece :=
  if i then (true,true) :: List.replicate L (false,false)
  else List.replicate L (true,false) ++ [(false,true)]

def schedules (L : ℕ) : Schedules Piece where
  paths := Set.range (path L)
  finite := Set.finite_range _
  inhabited := Set.range_nonempty _

def fixed (L : ℕ) (i : Bool) : Schedules Piece where
  paths := {path L i}
  finite := Set.finite_singleton _
  inhabited := Set.singleton_nonempty _

def information (L : ℕ) (i : Bool) (v : E) : ℝ :=
  if i then (L : ℝ)^2 * v.1^2 + L * v.2^2 else L * v.1^2 + (L : ℝ)^2 * v.2^2

def response (L : ℕ) (i : Bool) (v : E) : ℝ :=
  if i then (L : ℝ)^2 * v.1 + L * v.2 else L * v.1 + (L : ℝ)^2 * v.2

def energy (L : ℕ) : ℝ := (L : ℝ)^2 + L
def midpoint : E := (1/2,1/2)

variable (L : ℕ) (h : 0 < L)

theorem price (i : Bool) (v : E) :
    Declared.cost (Declared.price (pulses L h).segments v) (path L i) = information L i v := by
  cases i <;> simp [Declared.cost, path, List.sum_replicate,
    Pulses.price, information, pulses, nsmul_eq_mul, x, y]

theorem signal (i : Bool) (v : E) : (pulses L h).signal (path L i) v = response L i v := by
  cases i <;> simp [Pulses.signal,Declared.cost,path,List.sum_replicate,
    response,pulses,nsmul_eq_mul,x,y]

theorem cost (i : Bool) : (pulses L h).energy (path L i) = energy L := by
  cases i <;> simp [Pulses.energy,Declared.cost,path,List.sum_replicate,
    energy,pulses,nsmul_eq_mul,add_comm]

theorem fixed_value (i : Bool) (v : E) :
    (fixed L i).value (pulses L h).segments v = information L i v := by
  have he : (fixed L i).best (pulses L h).segments v = path L i :=
    (fixed L i).best_mem _ _
  rw [Schedules.value,he,price]

theorem value (v : E) :
    (schedules L).value (pulses L h).segments v =
      max (information L true v) (information L false v) := by
  apply le_antisymm
  · obtain ⟨i,he⟩ := (schedules L).best_mem (pulses L h).segments v
    rw [Schedules.value,← he,price]
    cases i <;> simp
  · rw [← price L h true,← price L h false]
    exact max_le ((schedules L).dominates _ _ _ ⟨true,rfl⟩)
      ((schedules L).dominates _ _ _ ⟨false,rfl⟩)

theorem midpoint_unit : g midpoint = 1 := by norm_num [target,midpoint]

theorem midpoint_value : (schedules L).value (pulses L h).segments midpoint = energy L / 4 := by
  rw [value]
  have he (i) : information L i midpoint = energy L / 4 := by
    cases i <;> simp [midpoint,information,energy] <;> ring
  rw [he,he,max_self]

theorem midpoint_minimum (v : E) (hv : g v = 1) :
    energy L / 4 ≤ (schedules L).value (pulses L h).segments v := by
  rw [value]
  have hh := le_max_left (information L true v) (information L false v)
  have hk := le_max_right (information L true v) (information L false v)
  have he : energy L ≤ 2 * (information L true v + information L false v) := by
    rw [target] at hv
    have ht : energy L * (v.1 + v.2)^2 = energy L := by rw [hv,one_pow,mul_one]
    have hu := mul_nonneg (show 0 ≤ energy L by unfold energy; positivity)
      (sq_nonneg (v.1-v.2))
    simp only [energy,information,ite_true,Bool.false_eq_true,ite_false] at *
    linarith only [ht,hu]
  linarith only [hh,hk,he]

#print axioms price
#print axioms signal
#print axioms cost
#print axioms value
#print axioms midpoint_value
#print axioms midpoint_minimum
end Coin
end QuantumLearning.StopBridge
