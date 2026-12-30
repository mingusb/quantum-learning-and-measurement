import StopBridgeTiltedQuota
open Real Finset Filter MeasureTheory
open scoped Topology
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

abbrev Trial (s : Schedule) (n : ℕ) := Fin n → Record s

def ideal (s : Schedule) (n : ℕ) (a : ℝ) (ω : Trial s n) (θ : ℝ) :=
  iid n (distribution s a θ) ω

def score (s : Schedule) (n : ℕ) := addUp (fun _ : Fin n => Z s)
def scale (s : Schedule) (n : ℕ) := n * (tip s * s.H)

def estimate (s : Schedule) (n : ℕ) (a : ℝ) (ω : Trial s n) :=
  wrap (a + score s n ω / scale s n)

def precision (m : ℕ) (s : Schedule) := (attempts m:ℝ) * s.H ^ 2
def budget (m : ℕ) (s : Schedule) := (1 + slack m) / precision m s + miss m

theorem ideal_mass (s : Schedule) (n : ℕ) (a θ : ℝ) :
    Distribution (fun ω => ideal s n a ω θ) := (mass s a θ).draws n

theorem total_first (s : Schedule) (n : ℕ) (a θ : ℝ) :
    avg (fun ω => ideal s n a ω θ) (score s n) =
      n * avg (distribution s a θ) (Z s) := by
  have hh := tuple_avg (r := fun _ : Fin n => distribution s a θ)
    (fun _ => mass s a θ) (fun _ => Z s)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh

theorem total_variance (h : Stage m s) (hx : |wrap (θ-a)| ≤ radius m) (n : ℕ) :
    varianceOf (fun ω => ideal s n a ω θ) (score s n) ≤
      n * ((1 + slack m) * tip s ^ 2) := by
  have hh := tuple_variance_bound (r := fun _ : Fin n => distribution s a θ)
    (fun _ => mass s a θ) (fun _ => Z s)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  linarith only [(le_abs_self _).trans (second_moment h hx)]

theorem precision_pos (h : Stage m s) : 0 < precision m s :=
  mul_pos (Nat.cast_pos.mpr h.n_pos) (pow_pos s.positive 2)

theorem budget_nonneg (m : ℕ) (s : Schedule) : 0 ≤ budget m s := by
  have hh := slack_nonneg m
  unfold budget precision
  exact add_nonneg (by positivity) (miss_nonneg m)

#print axioms ideal_mass
#print axioms total_first
#print axioms total_variance
end Carry
end QuantumLearning.StopBridge.Circle
