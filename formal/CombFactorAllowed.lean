import CombFactorReach

/-!
# Serial controls on reachable reference inputs

Reference data propagate through sequential composition and through
spectator registers. No regularity at infinity is assumed.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

variable {A B C I O F : Register}
variable {u : Update A B} {v : Update B C} {S : Set (Ket A)} {T : Set (Ket B)}

theorem Update.Valid.onSet (h : u.Valid) (S : Set (Ket A)) : ValidOn u S := by
  refine ⟨h.regular, h.isometry, ?_, fun x r _ => h.estimate x r⟩
  intro r _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), act_isometric h.reference, inner_self_eq_norm_sq]

theorem ValidOn.seq (hu : ValidOn u S) (hv : ValidOn v T)
    (hr : Set.MapsTo (act u.rest) S T) : ValidOn (u.thenDo v) S := by
  refine ⟨?_, fun x => (hv.isometry x).compose (hu.isometry x), ?_, ?_⟩
  · intro i j
    simp only [Update.thenDo, Matrix.mul_apply]
    exact Regular.sum univ (fun k z => v.active z i k * u.active z k j)
      (fun k => (hv.regular _ _).mul (hu.regular _ _))
  · intro r h
    rw [Update.thenDo, act_mul, hv.reference _ (hr h), hu.reference _ h]
  · intro x r h y hy
    simp only [Update.thenDo, act_mul, ← add_assoc]
    exact (hv.estimate _ _ (hr h) _ hy).trans (add_le_add_left (hu.estimate _ _ h _ hy) _)

theorem ValidOn.idle {X : Set (Ket I)} (hu : ValidOn u S) (i : I ≃ F × A) (o : O ≃ F × B)
    (hr : ∀ r ∈ X, ∀ f, columnSlice i r f ∈ S) : ValidOn (u.idle i o) X := by
  refine ⟨?_, fun x => (hu.isometry x).withIdle i o, ?_, ?_⟩
  · intro a b
    simp only [Update.idle, withIdle, submatrix_apply, carry]
    exact (Regular.const _).mul (hu.regular _ _)
  · intro r h
    rw [slice_norm o, slice_norm i]
    exact sum_congr rfl fun f _ => by
      rw [Update.idle, act_withIdle, hu.reference _ (hr _ h f)]
  · intro x r h y hy
    rw [potential_slice o, potential_slice i]
    simp only [Update.idle, act_withIdle, ← sum_add_distrib]
    exact sum_le_sum (fun f _ => hu.estimate _ _ (hr _ h f) _ hy)

theorem Allowed.valid (h : Allowed A B u S) : ValidOn u S := by
  induction h with
  | free h _ => exact (Update.free_valid h).onSet _
  | exposure h => exact h.valid
  | seq _ _ hr hu hv => exact hu.seq hv hr
  | idle _ i o hr hu => exact hu.idle i o hr

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.Allowed.valid
