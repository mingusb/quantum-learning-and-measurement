import StopBridgeProbeShift
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

omit [DecidableEq D] in
theorem cycle_exists (hd : 2 ≤ Fintype.card D) :
    ∃ σ : Equiv.Perm D, ∀ i, σ i ≠ i := by
  let _ : NeZero (Fintype.card D) := ⟨by omega⟩
  let e := Fintype.equivFin D
  let τ := Equiv.addRight (1 : Fin (Fintype.card D))
  refine ⟨(e.trans τ).trans e.symm,fun i hi => ?_⟩
  have hh : e i + 1 = e i := by
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply,τ,Equiv.coe_addRight]
      using congrArg e hi
  have h1 : (1 : Fin (Fintype.card D)) = 0 := add_left_cancel (hh.trans (add_zero _).symm)
  have h2 := congrArg Fin.val h1
  simp [Nat.mod_eq_of_lt hd] at h2

theorem outside_pair (hd : 3 ≤ Fintype.card D) (i j : D) :
    ∃ k : D, k ≠ i ∧ k ≠ j := by
  have h : #({i,j} : Finset D) < #(univ : Finset D) := by
    have hh := card_insert_le i ({j}:Finset D)
    rw [card_singleton] at hh
    rw [card_univ]
    exact lt_of_le_of_lt hh hd
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨k,by simpa only [mem_insert,mem_singleton,not_or] using hk⟩

def cycle (σ : Equiv.Perm D) (i j : D) := shift i j + 2 * shift (σ i) j

theorem cycle_balanced (σ : Equiv.Perm D) : Balanced (cycle σ) 3 := by
  intro j
  rw [show (∑ i, cycle σ i j) = ∑ i, (shift i j + 2 * shift (σ i) j) from rfl,
    sum_add_distrib,← Finset.mul_sum,Equiv.sum_comp σ (fun i => shift i j),
    shift_balanced j]
  norm_num

#print axioms cycle_exists
#print axioms outside_pair
#print axioms cycle_balanced
end Phase.Certification.Integrated
