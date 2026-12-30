import StopBridgeSlotAverage
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {U : Mat D} {F : Operation (Slots m D) (B × A)}

structure Experiment (F : Operation (Slots m D) (B × A)) : Prop where
  complete : Complete F
  normalized : ∀ C : Fin m → Mat (D × D), (∀ i, Channel (C i)) → Valid (F (tensor C))

omit [Fintype A] [DecidableEq B] in
theorem Experiment.preserves (hf : Experiment F) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    Preserves (average U F) := by
  intro C hc
  have h (i : Fin m) : Valid (F (tensor (Function.update (fun _ => choiOp U) i C))) := by
    apply hf.normalized
    intro j
    by_cases hj : j = i
    · rw [hj,Function.update_self]
      exact hc
    rw [Function.update_of_ne hj]
    exact unitary_channel _ hu
  have ht (i : Fin m) : marginal B A (F (tensor (Function.update (fun _ => choiOp U) i C))) =
      1 := by
    classical
    obtain ⟨_,_,P,hp,he⟩ := h i
    rw [← he,marginal_operator,hp]
  rw [average_apply,map_smul,map_sum]
  simp only [ht]
  exact matrixMean_const hm (1:Mat A)

theorem Experiment.simulator (hf : Experiment F) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D A B, Fintype.card S.R ≤ Fintype.card D * Fintype.card A ∧
      Minimal S.prep ∧ S.transform = average U F :=
  machine (hf.complete.average U) (hf.preserves hm hu)

theorem Experiment.literal (hf : Experiment F) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D A B, Fintype.card S.R ≤ Fintype.card D * Fintype.card A ∧
      ∀ X : Mat (D × D), S.transform X =
        (m:ℂ)⁻¹ • ∑ i : Fin m, F (tensor (Function.update (fun _ => choiOp U) i X)) := by
  obtain ⟨S,hr,_,he⟩ := hf.simulator hm hu
  exact ⟨S,hr,fun X => by rw [he,average_apply]⟩

#print axioms Experiment.preserves
#print axioms Experiment.simulator
#print axioms Experiment.literal
end Phase.Radius.Slot
