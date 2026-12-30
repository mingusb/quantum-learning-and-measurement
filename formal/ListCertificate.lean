import ListMeasured

/-! # A certificate from the winning list
The chosen exposure uses the observed score, including at zero signal.
Neither the winning index nor the target requires optimizing over global testers.
-/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Phase WordBinary WordFamily WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y : ∀ i, Mat (n i)} {α : ℝ} {k m l : ℕ}

variable (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i))

variable (O : Scheduler slots α) (F : ∀ j, Local (menu hv hx hy j))

def mark (s : ℕ) (j : Fin 32) := target (achieved hv hx hy O F s j)

theorem nonnegative_score (hα : 0 < α) (hm : ∀ w, (slots w).card ≤ m)
    (h : (m:ℝ) ≤ α * l) (j : Fin 32) :
    0 ≤ achieved hv hx hy O F (depth l) j :=
  (returned_bound (F j) O hα hm h _ (controls (F j) O (depth l))
     (legal (F j) O (depth l))).1

variable [DecidableEq ι]
theorem implement_mark (hα : 0 < α) (hm : ∀ w, (slots w).card ≤ m)
    (h : (m:ℝ) ≤ α * l) (j : Fin 32) :
    let w := slots (word (F j) O (depth l))
    realizesGap (onWord w S) (onWord w X) (onWord w Y)
      (α * mark hv hx hy O F (depth l) j / 5) := by
  intro w
  let Z := controls (F j) O (depth l)
  let t := mark hv hx hy O F (depth l) j
  have hb := target_max (nonnegative_score hv hx hy O F hα hm h j)
  have hh : price t ≤ achieved hv hx hy O F (depth l) j := hb.1.2
  unfold achieved at hh
  rw [ratio_eq] at hh
  have hz (i : w) : cross (S i) (Z i) := legal (F j) O (depth l) i
  have h₀ (i : w) : proc (onWord w S i) (onWord w X i) := hx i
  have h₁ (i : w) : proc (onWord w S i) (onWord w Y i) := hy i
  by_cases ht : 0 < t
  · exact measured (fun i => hv i) h₀ h₁ hz ht hb.1.1.2 hα O.range.2 (norm_root32 j)
      ((le_div_iff₀ (fee_pos hα h₀ h₁ hz)).mp hh)
  · exact trivial_gap hv (mul_nonpos_of_nonneg_of_nonpos hα.le (le_of_not_gt ht))

variable [Fintype Ω] [Nonempty Ω]

theorem mark_bounds (hα : 0 < α) (hm : ∀ w, (slots w).card ≤ m)
    (h : (m:ℝ) ≤ α * l) {j : Fin 32} (hj : ∀ k, achieved hv hx hy O F (depth l) k ≤
      achieved hv hx hy O F (depth l) j) :
    familyT slots S X Y ≤ mark hv hx hy O F (depth l) j ∧
      mark hv hx hy O F (depth l) j ≤ 1 := by
  have hb := target_max (nonnegative_score hv hx hy O F hα hm h j)
  refine ⟨?_,hb.1.1.2⟩
  by_cases ht : 0 < familyT slots S X Y
  · exact (search_target hv hx hy O F hα hm h ht hj).1
  · exact (le_of_not_gt ht).trans hb.1.1.1

end QuantumLearning.FifthSearch

#print axioms QuantumLearning.FifthSearch.nonnegative_score
#print axioms QuantumLearning.FifthSearch.implement_mark
#print axioms QuantumLearning.FifthSearch.mark_bounds
