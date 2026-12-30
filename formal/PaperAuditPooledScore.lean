import PaperAuditPooledPotential
import PaperAuditQuotaRates

/-!
# The generating function pays for all correct entries, even on correlated lists
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
open _root_.Phase.Metrology

variable {n : ℕ}
abbrev Law (n : ℕ) := Answers n → Answers n → ℝ

def announce (C : Mat (Answers n)) (g : Answers n) : Law n :=
  fun j x => if g = j then (C x x).re else 0

def average (p : Law n) (f : ℕ → ℝ) := ∑ g, ∑ x, f (errors g x) * p g x
def moment (p : Law n) := average p (fun j => score^j)
def within (p : Law n) (m : ℕ) := average p (fun j => if j ≤ m then 1 else 0)

theorem diagonal_entry (g x : Answers n) :
    tally g x x = ((score ^ errors g x : ℝ) : ℂ) := by
  rw [tally,Stream.tensor_apply,← tilted_power,Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [read_apply,ite_eq_left rfl,tilt]
  by_cases h : g i = x i
  · rw [h,ite_eq_left rfl,ite_eq_left rfl,Complex.ofReal_one]
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

lemma off_diagonal (g x y : Answers n) (h : x ≠ y) : tally g x y = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  rw [tally,Stream.tensor_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [read_apply,ite_eq_right hi])

lemma paid (C : Mat (Answers n)) (g : Answers n) :
    moment (announce C g) = rp C (tally g) := by
  unfold moment average
  rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
  · unfold rp
    rw [Matrix.trace,Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [diag_apply,Matrix.mul_apply,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · rw [diagonal_entry,announce,ite_eq_left rfl,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
    intro y _ hy
    rw [off_diagonal g y x hy,mul_zero]
  intro y _ hy
  simp [announce,Ne.symm hy]

theorem terminal_bound (K : Fin n → ℕ) {C : Mat (Answers n)} (hc : C.PosSemidef)
    (g : Answers n) : moment (announce C g) ≤ bank K C := by
  rw [paid]
  exact rp_order hc (tally_le K g)

#print axioms diagonal_entry
#print axioms paid
#print axioms terminal_bound
end QuantumLearning.GateTetra.Pooled
