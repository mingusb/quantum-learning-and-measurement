import BlockUncut
import BlockExpected

/-!
# Information controlled by the coordinate dimension

The diagonal terms cost at most 4d per charged specimen. The off-diagonal
terms have mean zero after summing over all records, including all choices
of schedule and stopping time.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Coherent

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype I]
  (m : Model D d) (w : Wires I D A) (ψ : State A)
  [DecidableEq I]

def off (i j : I) : ℝ := if i = j then 0 else ψ.R (swap m w i j)

variable {m w ψ} {u : Finset I}

omit [Fintype I] in
private theorem off_zero (h : Active.Silent m w ψ u) (i j : I)
    (hu : i ∉ u ∨ j ∉ u) : off m w ψ i j = 0 := by
  unfold off
  split
  · rfl
  · exact silent h _ _ ‹_› hu

private theorem extend (h : Active.Silent m w ψ u) :
    ∑ i ∈ u, ∑ j ∈ u, off m w ψ i j = ∑ i, ∑ j, off m w ψ i j := by
  calc
    _ = ∑ i ∈ u, ∑ j, off m w ψ i j := sum_congr rfl fun i _ =>
      sum_subset (subset_univ _) fun j _ hj => off_zero h i j (.inr hj)
    _ = _ := sum_subset (subset_univ _) fun i _ hi =>
      sum_eq_zero fun j _ => off_zero h i j (.inl hi)

theorem branch (h : Active.Silent m w ψ u) :
    (Matrix.trace (score m w ψ * score m w ψ)).re ≤
      4 * Fintype.card d * u.card + ∑ i, ∑ j, off m w ψ i j := by
  apply (uncut_live h).trans
  rw [← extend h]
  have h₀ (i j : I) : ψ.R (swap m w i j) =
      (if i = j then ψ.R (swap m w i i) else 0) + off m w ψ i j := by
    by_cases hi : i = j <;> simp [off, hi]
  have h₁ : ∑ i ∈ u, ∑ j ∈ u, ψ.R (swap m w i j) =
      ∑ i ∈ u, (ψ.R (swap m w i i) + ∑ j ∈ u, off m w ψ i j) := by
    refine sum_congr rfl fun i hi => ?_
    rw [sum_congr (s₁ := u) rfl (fun j _ => h₀ i j), sum_add_distrib, sum_ite_eq,
      ite_eq_left hi]
  rw [h₁, sum_add_distrib]
  apply add_le_add _ le_rfl
  apply (sum_le_sum fun i _ => diagonal m w ψ i).trans
  rw [sum_const, nsmul_eq_mul, mul_comm]

open Tester

variable {Ω : Type*} [Fintype Ω] {t : Tester Ω I A} {live : Ω → Finset I}

/-- No order indicators are needed when summing a single swap. -/
def Cancels (hn : t.Normalized m w) : Prop :=
  ∀ ⦃i j : I⦄, i ≠ j → ∑ y, t.p m w y * (post hn y).R (swap m w i j) = 0

private theorem mean_off {hn : t.Normalized m w} (h : Cancels hn) :
    ∑ y, t.p m w y * (∑ i, ∑ j, off m w (post hn y) i j) = 0 := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  by_cases hi : i = j
  · simp [off, hi]
  · simpa only [off, ite_eq_right hi] using h hi

theorem fisher (hn : t.Normalized m w) (h : Cancels hn) (hg : Active.Ignores t m w live)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (q : Coordinates d κ) :
    t.fisher q m w ≤ 2 * Fintype.card d * Active.cost (t.p m w) live := by
  have hy (y : Ω) : t.p m w y * energy hn y ≤
      4 * Fintype.card d * (t.p m w y * (live y).card) +
      t.p m w y * ∑ i, ∑ j, off m w (post hn y) i j := by
    by_cases hp : t.p m w y = 0
    · simp [hp]
    have hb := branch (Active.silent_of_ignores hn hg hp)
    rw [mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left hb (t.p_nonneg _ _ _)
  have hs := sum_le_sum (s := univ) fun y _ => hy y
  rw [sum_add_distrib, ← Finset.mul_sum, mean_off h, add_zero] at hs
  rw [Tester.fisher_eq q hn, Active.cost]
  linarith only [hs]

end Coherent

#print axioms Coherent.fisher

end QuantumLearning.Block

