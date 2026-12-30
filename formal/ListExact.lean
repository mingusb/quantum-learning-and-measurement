import ListWinner

/-! # One fifth from a short exact search

The scheduler must optimize sums of nonnegative slot weights exactly.
No positive lower bound on the discrimination advantage is needed.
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

variable [Fintype Ω] [Nonempty Ω] [DecidableEq ι]
    (O : Scheduler slots 1) (F : ∀ j, Local (menu hv hx hy j))

theorem choice_one (hm : ∀ w, (slots w).card ≤ m) {j : Fin 32}
    (hj : ∀ k, achieved hv hx hy O F (depth m) k ≤ achieved hv hx hy O F (depth m) j) :
    let w := slots (word (F j) O (depth m))
    realizesGap (onWord w S) (onWord w X) (onWord w Y) (familyT slots S X Y/5) := by
  intro w
  by_cases ht : 0 < familyT slots S X Y
  · have hs := search_price hv hx hy O F zero_lt_one hm (l:=m) (by simp) ht hj
    unfold achieved at hs
    rw [ratio_eq,full] at hs
    have hz (i : w) : cross (S i) (controls (F j) O (depth m) i) :=
      legal (F j) O (depth m) i
    have hu := (familyT_upper slots hv hx hy).trans (min_le_left _ _)
    have h₀ (i : w) : proc (onWord w S i) (onWord w X i) := hx i
    have h₁ (i : w) : proc (onWord w S i) (onWord w Y i) := hy i
    exact design_fifth (fun i => hv i) h₀ h₁ hz ht hu (norm_root32 j)
      ((le_div_iff₀ (allowance_pos h₀ h₁ hz)).mp hs)
  · exact trivial_gap hv (le_of_not_gt ht)

open CombFactor
variable {P : ι → List Port} {U V : ∀ i, Sq (P i) ℂ}

theorem exact_search (hm : ∀ w, (slots w).card ≤ m)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hu : ∀ i, proc (portSpace (P i)) (U i)) (hv' : ∀ i, proc (portSpace (P i)) (V i)) :
    letI : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
    let hV : ∀ i, traceless (spaces P i) := fun i => portSpace_traceless (P i)
    ∀ G : ∀ j, Local (menu (X:=U) (Y:=V) hV hu hv' j), ∃ j : Fin 32,
      (∀ k, achieved hV hu hv' O G (depth m) k ≤ achieved hV hu hv' O G (depth m) j) ∧
      let w := word (G j) O (depth m)
      PhysicalFifth (fun i : slots w => P i) (onWord (slots w) U) (onWord (slots w) V)
        (familyT slots (spaces P) U V) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) U) c z) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) V) c z) := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  intro hV G
  obtain ⟨j,hj⟩ := best_score hV hu hv' O G (depth m)
  obtain ⟨Z,u,H,K,h⟩ := choice_one hV hu hv' O G hm hj
  let w := word (G j) O (depth m)
  have hc : Certificate (spaces (fun i : slots w => P i)) (onWord (slots w) U)
      (onWord (slots w) V) (6*(familyT slots (spaces P) U V/5)) Z u H K := h
  have hp := hc.physical (fun i => ha i) (fun i => ho i)
  unfold Physical at hp
  simp only [mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)] at hp
  exact ⟨j,hj,hp,
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hu i),
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hv' i)⟩

end QuantumLearning.FifthSearch

#print axioms QuantumLearning.FifthSearch.choice_one
#print axioms QuantumLearning.FifthSearch.exact_search
