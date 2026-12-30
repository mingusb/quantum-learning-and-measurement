import WordSelectionAngular

/-!
# Selecting a laboratory measurement using nonnegative additive weights
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open WordFamily WordBinary

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i))

variable (O : Scheduler slots α) (F : ∀ j, Local (binary hv hx hy j))
    [Fintype Ω] [Nonempty Ω]

variable [DecidableEq ι]

theorem binary_choice (hm : ∀ w, (slots w).card ≤ m)
    (hs : 1 + 6 * (m:ℝ) ≤ factor s)
    {j : Fin 32} (hb : ∀ k, contrast hv hx hy O F s k ≤ contrast hv hx hy O F s j)
    {G : ∀ i : slots ((F j).chosen O s), Mat (n i)}
    (hG : ∀ i : slots ((F j).chosen O s), tester (S i) (G i)) :
    let I := slots ((F j).chosen O s)
    ∃ u H K, Certificate (onWord I S) (onWord I X) (onWord I Y)
      (α * familyT slots S X Y)
      (design (onWord I X) (onWord I Y) ((F j).setting O s) G) u H K :=
  from_score (fun i => hx i) (fun i => hy i) ((F j).valid O s) hG
    (angular hv hx hy O F hm hs hb) (limit hv hx hy O)

theorem binary_sixth (hm : ∀ w, (slots w).card ≤ m) :
    ∃ j, (∀ k, contrast hv hx hy O F (rounds m) k ≤ contrast hv hx hy O F (rounds m) j) ∧
      let I := slots ((F j).chosen O (rounds m))
      achievable (onWord I S) (onWord I X) (onWord I Y) (α * familyT slots S X Y) := by
  obtain ⟨j, _, h⟩ := Finset.univ.exists_max_image
    (contrast hv hx hy O F (rounds m)) Finset.univ_nonempty
  have hb k := h k (Finset.mem_univ k)
  obtain ⟨u,H,K,hc⟩ := binary_choice hv hx hy O F hm (rounds_enough m)
    hb (fun i => uniform_tester (hv i))
  exact ⟨j,hb,_,u,H,K,hc⟩

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.binary_choice
#print axioms QuantumLearning.WordSelection.binary_sixth

