import LearnBridgeCqInstrument

/-!
# A binary register representation of any event, measurable in the upstream history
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
open ProbabilityTheory
variable (μ : Measure Ω) (s : Set Ω)

def labels (s : Set Ω) (b : Bool) := if b then s else sᶜ

def bit := Matrix.diagonal (fun b => (μ.real (labels s b) : ℂ))

theorem bit_nonnegative : 0 ≤ bit μ s :=
  (Matrix.PosSemidef.diagonal (fun _ => Complex.nonneg_iff.mpr
    ⟨measureReal_nonneg,rfl⟩ : (0:Bool → ℂ) ≤ (fun b => (μ.real (labels s b) : ℂ)))).nonneg

def encoded := State.point () (bit μ s) (bit_nonnegative μ s)

def read : Test Unit Bool Unit where
  split := ⟨fun _ => (),fun j => by cases j; simp⟩
  ask _ := Matrix.single true true 1
  lo _ := by
    have h := Matrix.posSemidef_conjTranspose_mul_self
      (Matrix.single true true (1:ℂ) : Mat Bool)
    simpa [Matrix.conjTranspose_single,Matrix.single_mul_single_same] using h.nonneg
  hi _ := by
    have h := Matrix.posSemidef_conjTranspose_mul_self
      (Matrix.single false false (1:ℂ) : Mat Bool)
    have he : (1:Mat Bool) - Matrix.single true true 1 = Matrix.single false false 1 := by
      rw [sub_eq_iff_eq_add,← Matrix.sum_single_one,Fintype.sum_bool,add_comm]
    rw [← sub_nonneg,he]
    simpa [Matrix.conjTranspose_single,Matrix.single_mul_single_same] using h.nonneg

theorem read_encoded : read.value (encoded μ s) = μ.real s := by
  rw [encoded,Test.point]
  change (Matrix.single true true (1:ℂ) * bit μ s).trace.re = _
  rw [Matrix.trace_single_mul,one_smul,bit,Matrix.diagonal_apply_eq,Complex.ofReal_re]
  rfl

variable {s}

theorem strong (K : Kernel Y Ω) (hs : MeasurableSet s) (t : Set Unit) (ht : MeasurableSet t) :
    StronglyMeasurable (fun y => (encoded (K y) s).op t) := by
  by_cases h : () ∈ t
  · have he : ∀ y, (encoded (K y) s).op t = bit (K y) s :=
      fun y => VectorMeasure.dirac_apply_of_mem ht h
    simp_rw [he]
    let L (x : Bool → ℝ) := Matrix.diagonal (fun b => (x b : ℂ))
    have hc : Continuous L := by
      refine continuous_matrix fun i j => ?_
      by_cases hij : i = j
      · subst j
        simp only [L,Matrix.diagonal_apply_eq]
        fun_prop
      simp [L,Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
    refine hc.comp_stronglyMeasurable (f := fun y b => (K y).real (labels s b)) ?_
    refine Measurable.stronglyMeasurable (Measurable.of_eval fun b => ?_)
    exact (K.measurable_coe (s := labels s b) (by cases b; exact hs.compl; exact hs)).ennreal_toReal
  have he : ∀ y, (encoded (K y) s).op t = 0 := fun _ => VectorMeasure.dirac_apply_of_notMem h
  simp_rw [he]
  exact stronglyMeasurable_const

#print axioms read_encoded
#print axioms strong

end Register
end Cq
end QuantumLearning.Control
