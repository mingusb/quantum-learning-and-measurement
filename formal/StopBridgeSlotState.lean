import StopBridgeSlotChannel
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

variable {U : Mat D} {F : Operation (Slots m D) B} {H : B → Mat (Slots m D)}

def asChannel (B : Type) : Operation B (B × Unit) where
  toFun X := X.submatrix Prod.fst Prod.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype B] [DecidableEq B] in
theorem asChannel_source (X : Mat B) : source (asChannel B X) = X := rfl

omit [Fintype B] [DecidableEq B] in
theorem asChannel_complete (B : Type) : Complete (asChannel B) := by
  intro R _ _ X hx
  exact hx.submatrix (fun i : R × B × Unit => (i.1,i.2.1))

omit [DecidableEq B] in
theorem Complete.matrix {G : Operation A B} (hG : Complete G)
    {X : Mat A} (hx : X.PosSemidef) : (G X).PosSemidef := by
  classical
  obtain ⟨P,rfl⟩ := kraus hG.positive
  rw [applyK_eval]
  exact Matrix.posSemidef_sum _ (fun _ _ => hx.mul_mul_conjTranspose_same _)

structure StateExperiment (F : Operation (Slots m D) B) : Prop where
  complete : Complete F
  mass : ∀ C : Fin m → Mat (D × D), (∀ i, Channel (C i)) → (F (tensor C)).trace = 1

theorem StateExperiment.experiment (hf : StateExperiment F) :
    Experiment ((asChannel B).comp F) := by
  refine ⟨(asChannel_complete B).comp hf.complete,fun C hc => (valid_iff _).mpr ⟨?_,?_⟩⟩
  · exact (hf.complete.matrix (tensor_psd C fun i => (hc i).1)).submatrix _
  ext i j
  rw [Matrix.one_apply,ite_eq_left (Subsingleton.elim _ _)]
  exact hf.mass C hc

theorem StateExperiment.simulator (hf : StateExperiment F) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D Unit B, Fintype.card S.R ≤ Fintype.card D ∧
      (∀ C : Mat (D × D), source (S.transform C) =
        (m:ℂ)⁻¹ • ∑ i : Fin m, F (tensor (Function.update (fun _ => choiOp U) i C))) ∧
      Matches U (source ∘ S.install m U) (original F) := by
  obtain ⟨S,hr,_,hs⟩ := hf.experiment.simulator hm hu
  rw [Fintype.card_unit,mul_one] at hr
  refine ⟨S,hr,fun C => ?_,through (simultaneous hs hm hu).1 source⟩
  rw [hs,average_apply,map_smul,map_sum]
  simp only [LinearMap.comp_apply,asChannel_source]

#print axioms StateExperiment.experiment
#print axioms StateExperiment.simulator
end Phase.Radius.Slot
