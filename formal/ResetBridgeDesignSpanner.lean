import ResetBridgeDesignBasis
open Matrix Finset
open scoped Matrix

noncomputable section
namespace QuantumLearning.Reset.Reuse.Design

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {B : Matrix ι ι ℝ} {x y H : ι → ℝ} {v : κ → ι → ℝ}

theorem continuous_det :
    Continuous (fun v : κ → ι → ℝ => (information v).det) := by
  apply Continuous.matrix_det
  apply continuous_finsetSum
  intro i _
  apply continuous_matrix
  intro j k
  simp only [vecMulVec_apply]
  fun_prop

theorem spanner [Nonempty ι] {S : Set (ι → ℝ)}
    (hc : IsCompact S) (hS : Separating S)
    (hr : Fintype.card κ = 2 * Fintype.card ι - 1) :
    ∃ v : κ → ι → ℝ, (∀ i, v i ∈ S) ∧
      ∀ y ∈ S, ∀ H, (y ⬝ᵥ H) ^ 2 ≤ ∑ i, (v i ⬝ᵥ H) ^ 2 := by
  classical
  have hp : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨u, hu, hpos⟩ := seed hS (show Fintype.card ι ≤ Fintype.card κ by omega)
  have hs := isCompact_univ_pi (fun _ : κ => hc)
  have hh : u ∈ Set.univ.pi (fun _ : κ => S) := fun i _ => hu i
  obtain ⟨v, hv, hm⟩ := hs.exists_isMaxOn ⟨u, hh⟩ continuous_det.continuousOn
  have h : 0 < (information v).det := hpos.trans_le (hm hh)
  refine ⟨v, fun i => hv i (Set.mem_univ _), fun y hy => transfer h ?_⟩
  apply leverage_le_one h hr
  intro i
  rw [← replace]
  apply hm
  intro j _
  by_cases hj : j = i
  · subst j
    simpa
  rw [Function.update_of_ne hj]
  exact hv j (Set.mem_univ _)

end QuantumLearning.Reset.Reuse.Design

#print axioms QuantumLearning.Reset.Reuse.Design.spanner
