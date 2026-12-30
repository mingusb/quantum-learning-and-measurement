import StopBridgeCarry
open Real Finset Filter MeasureTheory Matrix Phase
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}

namespace Carry
variable {i j : ℕ}

open Rotation


abbrev block (s : Schedule) := Repeat.block s.grid s.law.pos
abbrev arms (s : Schedule) := controls s.grid s.law.pos
abbrev feed (s : Schedule) (x : ℝ) := inputs s.grid s.law.pos x

def live (s : Schedule) (i : ℕ) := (block s).live (arms s) (tail s.R s.q) i
def sent (s : Schedule) (i : ℕ) := (block s).sent (arms s) (tail s.R s.q) i

theorem pass (hi : i < s.R) (x : ℝ)
    (h : live s i (feed s x) = ray (r s i * A s x i) (Y s x i)) :
    sent s i (feed s x) = ray (r s i * A s x (i+1)) (Y s x (i+1)) := by
  have ht := stretch (F := live s i) (θ := x) h i
  rw [stretch_eq hi,horizontal hi,vertical] at ht
  exact ht

theorem arrival (hi : i < s.R) (x : ℝ) :
    live s i (feed s x) = ray (r s i * A s x i) (Y s x i) := by
  induction i with
  | zero =>
    rw [A_start,Y_start,r_start,one_mul,ray_seed]
    rfl
  | succ i ih =>
    have hk : i < s.R := Nat.lt_of_succ_lt hi
    have he := pass hk x (ih hk)
    have hh : i < terminal s := by rw [terminal]; omega
    change Qubit.filter (Qubit.keep (Block.transmit (tail s.R s.q) i))
      (sent s i (feed s x)) = _
    rw [he,continue_ray,← mul_assoc,rescale hh]

theorem before_exit (hi : i < s.R) (x : ℝ) :
    sent s i (feed s x) = ray (r s i * A s x (i+1)) (Y s x (i+1)) :=
  pass hi x (arrival hi x)

theorem early (hi : i < terminal s) (x : ℝ) :
    emitted s.grid s.law.pos s.q (terminal s) i x =
      ray (Block.reflect (tail s.R s.q) i * r s i * A s x (i+1)) 0 := by
  rw [emitted,Block.emit,ite_eq_left hi]
  change Qubit.filter _ (sent s i (feed s x)) = _
  rw [before_exit (hi.trans (t_lt s)),stop_ray,← mul_assoc]

theorem final (s : Schedule) (x : ℝ) :
    emitted s.grid s.law.pos s.q (terminal s) (terminal s) x =
      ray (tip s * A s x s.R) (Y s x s.R) := by
  rw [emitted,Block.emit,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
  change sent s (terminal s) (feed s x) = _
  rw [before_exit (t_lt s),t_end]
  rfl

#print axioms arrival
#print axioms early
#print axioms final
end Carry
end QuantumLearning.StopBridge.Circle
