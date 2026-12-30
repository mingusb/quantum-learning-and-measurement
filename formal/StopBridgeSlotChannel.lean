import StopBridgeSlotReference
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

theorem Experiment.single_effective_call (hf : Experiment F) (hm : 0 < m)
    (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D A B, Fintype.card S.R ≤ Fintype.card D * Fintype.card A ∧
      (∀ C : Mat (D × D), S.transform C =
        (m:ℂ)⁻¹ • ∑ i : Fin m, F (tensor (Function.update (fun _ => choiOp U) i C))) ∧
      (∀ C, Channel C → Valid (S.transform C)) ∧
      (S.install m U U = F (copies m (choiOp U))) ∧
      fderiv ℝ (S.install m U) U = fderiv ℝ (fun V => F (copies m (choiOp V))) U ∧
      Matches U (S.install m U) (original F) ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Mat (A × R)),
        Matches U (fun V => applyWith (S.install m U V) X)
          (fun V => applyWith (F (copies m (choiOp V))) X) := by
  obtain ⟨S,hr,_,hs⟩ := hf.simulator hm hu
  refine ⟨S,hr,fun C => by rw [hs,average_apply],fun _ => S.physical,
    (simultaneous hs hm hu).1.1,?_,simultaneous hs hm hu⟩
  rw [installed hs]
  exact derivative_eq hm hu F

#print axioms Experiment.single_effective_call
end Phase.Radius.Slot
