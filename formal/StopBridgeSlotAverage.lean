import StopBridgeSlotMachine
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

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] in
theorem Complete.comp {F : Operation A B} {G : Operation D A}
    (hf : Complete F) (hg : Complete G) : Complete (F.comp G) := by
  intro R _ _ X hx
  exact hf R _ (hg R X hx)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem Complete.mean {F : Fin m → Operation A B} (hf : ∀ i, Complete (F i)) :
    Complete ((m:ℂ)⁻¹ • ∑ i, F i) := by
  intro R _ _ X hx
  have he : beside ((m:ℂ)⁻¹ • ∑ i, F i) X =
      (m:ℂ)⁻¹ • ∑ i, beside (F i) X := by
    ext i j
    simp [beside,LinearMap.sum_apply,Matrix.sum_apply]
  rw [he]
  have hm : 0 ≤ (m:ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  exact (posSemidef_sum _ (fun i _ => hf i _ _ hx)).smul hm

def insert (U : Mat D) (i : Fin m) : Operation (D × D) (Slots m D) :=
  applyK (fun _ : Unit => attachSlot i U)

def average (U : Mat D) (F : Operation (Slots m D) B) : Operation (D × D) B :=
  (m:ℂ)⁻¹ • ∑ i : Fin m, F.comp (insert U i)

theorem insert_apply (U : Mat D) (i : Fin m) (X : Mat (D × D)) :
    insert U i X = tensor (Function.update (fun _ => choiOp U) i X) := by
  rw [insert,applyK_eval,Fintype.sum_unique,attach_tensor]

omit [Fintype B] [DecidableEq B] in
theorem average_apply (U : Mat D) (F : Operation (Slots m D) B) (X : Mat (D × D)) :
    average U F X =
      (m:ℂ)⁻¹ • ∑ i : Fin m, F (tensor (Function.update (fun _ => choiOp U) i X)) := by
  simp only [average,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,insert_apply]

omit [Fintype B] [DecidableEq B] in
theorem Complete.average {F : Operation (Slots m D) B} (hf : Complete F) (U : Mat D) :
    Complete (Slot.average U F) :=
  .mean (fun _ => hf.comp (applyK_complete _))

#print axioms Complete.mean
#print axioms average_apply
#print axioms Complete.average
end Phase.Radius.Slot
