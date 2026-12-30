import GatePairDependence

/-!
# Three classical instructions suffice

The reduction applies to any homogeneous family of feasible responses
bounded above by trace. It does not require differentiability, a
strictly positive prior or existence of a maximizing response.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Gram

structure Family (F : Gram → ℝ → Prop) : Prop where
  zero : F 0 0
  bound : ∀ {G v}, F G v → v ≤ G.mass
  scale : ∀ {G v x} (hx : 0 ≤ x), F G v → F (G.scale x hx) (x*v)

variable {r : Type} [Fintype r] {G : Gram} {F : Gram → ℝ → Prop}

theorem Family.pad (h : Family F) (P : r → Gram) (v : r → ℝ)
    (hp : G.Parts P) (hv : ∀ i, F (P i) (v i)) (e : r ↪ Fin 3) :
    ∃ (Q : Fin 3 → Gram) (w : Fin 3 → ℝ), G.Parts Q ∧ (∀ i, F (Q i) (w i)) ∧
      (∑ i, v i) = ∑ i, w i := by
  let Q := Function.extend e P (fun _ => 0)
  let w := Function.extend e v (fun _ => 0)
  have hs (f : Gram → ℝ) (hf : f 0 = 0) :
      ∑ i, f (P i) = ∑ i, f (Q i) := by
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro j hj
      rw [show Q j = 0 from Function.extend_apply' _ _ _ hj,hf]
    · intro i
      rw [show Q (e i) = P i from e.injective.extend_apply ..]
  refine ⟨Q,w,⟨hp.left.trans (hs a rfl),hp.right.trans (hs b rfl),
    hp.cross.trans (hs c rfl)⟩,?_,?_⟩
  · intro j
    unfold Q w
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      rw [e.injective.extend_apply,e.injective.extend_apply]
      exact hv i
    · rw [Function.extend_apply' _ _ _ hj,Function.extend_apply' _ _ _ hj]
      exact h.zero
  · exact Fintype.sum_of_injective e e.injective _ _
      (fun _ hj => Function.extend_apply' _ _ _ hj)
      (fun _ => (e.injective.extend_apply ..).symm)

theorem Family.three {r : Type} [Fintype r] (h : Family F) (P : r → Gram) (v : r → ℝ)
    (hp : G.Parts P) (hv : ∀ i, F (P i) (v i)) :
    ∃ (Q : Fin 3 → Gram) (w : Fin 3 → ℝ), G.Parts Q ∧ (∀ i, F (Q i) (w i)) ∧
      (∑ i, v i) ≤ ∑ i, w i := by
  classical
  rcases le_or_gt (Fintype.card r) 3 with he | he
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (he.trans_eq (Fintype.card_fin 3).symm)
    obtain ⟨Q,w,hQ,hw,hh⟩ := h.pad P v hp hv e
    exact ⟨Q,w,hQ,hw,hh.le⟩
  · obtain ⟨k,x,hx,hQ,hs⟩ := remove P v hp he (fun i => h.bound (hv i))
    obtain ⟨R,u,hr,hu,ht⟩ := h.three _ (fun i : {i // i ≠ k} => x i * v i)
      hQ (fun i => h.scale (hx i) (hv i))
    exact ⟨R,u,hr,hu,hs.trans ht⟩
termination_by Fintype.card r
decreasing_by
  classical
  exact Fintype.card_subtype_lt (x := k) (not_not.mpr rfl)

end Gram

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gram.Family.pad
#print axioms QuantumLearning.GatePair.Gram.Family.three
