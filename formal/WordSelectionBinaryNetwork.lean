import WordSelectionBinary

/-!
# One qubit between laboratories using the computed sequence
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open CombFactor WordFamily WordBinary
variable {ι Ω : Type} {P : ι → List Port} {X Y : ∀ i, Sq (P i) ℂ}
  [DecidableEq ι] [Fintype Ω] [Nonempty Ω] {α : ℝ} {m : ℕ}

theorem binary_physical {slots : Ω → Finset ι} (O : Scheduler slots α) (hm : ∀ w, (slots w).card ≤ m)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hx : ∀ i, proc (portSpace (P i)) (X i)) (hy : ∀ i, proc (portSpace (P i)) (Y i)) :
    letI : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
    let hV : ∀ i, traceless (spaces P i) := fun i => portSpace_traceless (P i)
    ∀ F : ∀ j, Local (binary (X := X) (Y := Y) hV hx hy j), ∃ j : Fin 32,
      (∀ k, contrast hV hx hy O F (rounds m) k ≤ contrast hV hx hy O F (rounds m) j) ∧
      let w := (F j).chosen O (rounds m)
      Physical (fun i : slots w => P i) (onWord (slots w) X) (onWord (slots w) Y)
        (α * familyT slots (spaces P) X Y) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) X) c z) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) Y) c z) := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  intro hv F
  obtain ⟨j, hb, Z, u, H, K, h⟩ := binary_sixth hv hx hy O F hm
  let w := (F j).chosen O (rounds m)
  have hc : Certificate (spaces (fun i : slots w => P i)) (onWord (slots w) X)
      (onWord (slots w) Y) (α * familyT slots (spaces P) X Y) Z u H K := h
  exact ⟨j, hb, hc.physical (fun i => ha i) (fun i => ho i),
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hx i),
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hy i)⟩


end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.binary_physical

