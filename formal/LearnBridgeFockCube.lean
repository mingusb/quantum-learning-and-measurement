import LearnBridgeFockRemainder

/-!
# Unrestricted deterministic coefficients on the labelled cube
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
namespace Dyson

open Wick
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
open Lines.Expansion (subset_unit slice face face_bound fluxAt flux_int heisenberg Ahead)
variable {ι Y : Type} [Fintype ι] [MeasurableSpace Y] {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {k r n : ℕ} {l : List (Stamp ι)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M G : ℝ} (R : Receiver ι H G)

omit [Fintype ι]

def cell (u : Row (Slot ι) k) (f : List (Stamp ι) → ℂ) (l : List (Stamp ι)) :=
  ∫ t, f (stamps u t ++ l) ∂cube k

theorem cell_int (h : Tested f B) (u : Row (Slot ι) k) (l : List (Stamp ι)) :
    Integrable (fun t => f (stamps u t ++ l)) (cube k) :=
  (integrable_const B).mono' (h.stamps_strong u l).aestronglyMeasurable
    (Eventually.of_forall fun _ => h.bounded _)

theorem cell_step (h : Tested f B) (u : Row (Slot ι) k)
    (v : Slot ι) (l : List (Stamp ι)) :
    cell (Fin.cons v u) f l =
      ∫ t, ∫ s, f (atTime v s :: (stamps u t ++ l)) ∂single ∂cube k := by
  have hi := ((extend_preserves k).integrable_comp_emb
    (extend k).measurableEmbedding).mpr (cell_int h (Fin.cons v u) l)
  rw [cell,← (extend_preserves k).integral_comp' (fun t => f (stamps (Fin.cons v u) t ++ l))]
  refine (integral_prod_symm _ hi).trans ?_
  simp only [Function.comp_apply,extend_apply,stamps,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,
    List.cons_append]

theorem cell_outer (h : Tested f B) (u : Row (Slot ι) k)
    (v : Slot ι) (l : List (Stamp ι)) :
    Integrable (fun t => ∫ s, f (atTime v s :: (stamps u t ++ l)) ∂single) (cube k) := by
  have hi := ((extend_preserves k).integrable_comp_emb
    (extend k).measurableEmbedding).mpr (cell_int h (Fin.cons v u) l)
  simpa only [Function.comp_apply,extend_apply,stamps,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,
    List.cons_append] using hi.integral_prod_right

theorem inserted_int (h : Tested f B) (v : Slot ι) (l : List (Stamp ι)) :
    Integrable (fun s => f (atTime v s :: l)) single := by
  have hm := h.regular (⟨some v,id,measurable_id⟩ :: l.map (Timer.fixed (Y := ℝ)))
  have he (s : ℝ) :
      read (⟨some v,id,measurable_id⟩ :: l.map Timer.fixed) s = atTime v s :: l := by
    change atTime v s :: read (l.map Timer.fixed) s = _
    rw [read_fixed]
  simp_rw [he] at hm
  exact (integrable_const B).mono' hm.aestronglyMeasurable (Eventually.of_forall fun _ => h.bounded _)

#print axioms cell_step
#print axioms cell_outer

end Dyson
end Boson
end QuantumLearning.Stationary
