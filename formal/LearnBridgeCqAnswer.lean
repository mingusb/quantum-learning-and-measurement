import LearnBridgeCqRecord

/-!
# Terminal binary encoding without increasing the exposure budget
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Cq
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL pair_sub pair_sub_left traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
open Density (Ix chart density)
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

open Matrix
namespace Register
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (D : Detector Ω H F)

def question (s : Set Ω) (b : Bool) :=
  let A := (chart H).symm (Readout.effect (D.branch s))
  if b then A else 1-A

theorem question_pos (hs : MeasurableSet s) (b : Bool) : 0 ≤ question D s b := by
  cases b
  · have h : Readout.effect (D.branch s) ≤ 1 :=
      (ContinuousLinearMap.norm_map_le_norm_iff_le _).mp fun x =>
        ((D.branch s).le_of_opNorm_le (D.small hs) x).trans_eq (one_mul _)
    have h' := map_nonneg (chart H).symm (sub_nonneg.mpr h)
    rw [map_sub,map_one] at h'
    exact h'
  exact map_nonneg (chart H).symm (D.branch s).isPositive_adjoint_comp_self.nonneg

theorem question_total : ∑ b, question D s b = 1 := by
  simp [question]

def store (hs : MeasurableSet s) := write (question D s) (question_pos D hs) (question_total D)

theorem answer (hs : MeasurableSet s) (v : Joint E H) (b : Bool) :
    reduced v (chart H (question D s b)) = (D.localLaw v).real (labels s b) := by
  have hc : (D.localLaw v).real s = ‖send (D.branch s) v‖^2 := by
    rw [Measure.real,D.local_apply v hs,ENNReal.toReal_ofReal (sq_nonneg _)]
  have hf : IsFiniteMeasure (D.localLaw v) :=
    ⟨by rw [Detector.local_univ]; exact ENNReal.ofReal_lt_top⟩
  cases b
  · simp only [question,labels,Bool.false_eq_true,↓reduceIte,map_sub,map_one,
      StarAlgEquiv.apply_symm_apply,Readout.reduced_one,Readout.reduced_effect,
      measureReal_compl hs,hc]
    rw [Measure.real,Detector.local_univ,ENNReal.toReal_ofReal (sq_nonneg _)]
  simp only [question,labels,↓reduceIte,StarAlgEquiv.apply_symm_apply,Readout.reduced_effect,hc]

theorem encoding (hs : MeasurableSet s) (v : Joint E H) :
    release (store D hs) () v = encoded (D.localLaw v) s := by
  have he : (store D hs).out (density v) = bit (D.localLaw v) s := by
    rw [store,readout]
    simp_rw [answer D hs]
    rfl
  unfold release encoded
  congr 1

#print axioms encoding

end Register
end Cq
end QuantumLearning.Control
