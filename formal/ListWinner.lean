import ListDirections

/-! # Choose the largest of the actual returned scores

The target can be computed from the score, without access to the
optimum of the unrestricted discrimination problem.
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

def achieved (s : ℕ) (j : Fin 32) :=
  value (menu hv hx hy j) α _ (controls (F j) O s)

lemma best_score (s : ℕ) :
    ∃ j, ∀ k, achieved hv hx hy O F s k ≤ achieved hv hx hy O F s j := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (achieved hv hx hy O F s) Finset.univ_nonempty
  exact ⟨j,fun k => hj k (Finset.mem_univ k)⟩

variable [Fintype Ω] [Nonempty Ω] [DecidableEq ι]

theorem search_price (hα : 0 < α) (hm : ∀ w, (slots w).card ≤ m)
    (h : (m:ℝ) ≤ α * l) (ht : 0 < familyT slots S X Y)
    {j : Fin 32} (hj : ∀ k, achieved hv hx hy O F (depth l) k ≤
        achieved hv hx hy O F (depth l) j) :
    price (familyT slots S X Y) ≤ achieved hv hx hy O F (depth l) j := by
  obtain ⟨k,w,Z,hz,hs⟩ := grid_witness hv hx hy slots ht
  exact hs.trans (((returned_bound (F k) O hα hm h w Z hz).2).trans (hj k))

theorem search_target (hα : 0 < α) (hm : ∀ w, (slots w).card ≤ m)
    (h : (m:ℝ) ≤ α * l) (ht : 0 < familyT slots S X Y)
    {j : Fin 32} (hj : ∀ k, achieved hv hx hy O F (depth l) k ≤
        achieved hv hx hy O F (depth l) j) :
    let b := achieved hv hx hy O F (depth l) j
    let w := slots (word (F j) O (depth l))
    let Z := controls (F j) O (depth l)
    familyT slots S X Y ≤ target b ∧ target b ≤ 1 ∧
      price (target b) * fee α (onWord w X) (onWord w Y) Z ≤
      (root32 j * Stream.binaryContrast (onWord w X) (onWord w Y) Z).re := by
  intro b w Z
  have hu : familyT slots S X Y ≤ 1 := (familyT_upper slots hv hx hy).trans (min_le_left _ _)
  have hs := search_price hv hx hy O F hα hm h ht hj
  have hb := target_max ((price_pos ht hu).le.trans hs)
  refine ⟨hb.2 ⟨⟨ht.le,hu⟩,hs⟩,hb.1.1.2,?_⟩
  have hf : 0 < fee α (onWord w X) (onWord w Y) Z :=
    fee_pos (V:=onWord w S) hα (fun i => hx i) (fun i => hy i) (legal (F j) O (depth l))
  have hg : price (target b) ≤ b := hb.1.2
  conv_rhs at hg => unfold b achieved; rw [ratio_eq]
  exact (le_div_iff₀ hf).mp hg

end QuantumLearning.FifthSearch

#print axioms QuantumLearning.FifthSearch.best_score
#print axioms QuantumLearning.FifthSearch.search_price
#print axioms QuantumLearning.FifthSearch.search_target
