import LearnBridgeCqTrace

/-!
# Common positive densities for any two classical and quantum outputs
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

variable {μ : Measure Ω} {P Q : State Ω I}

structure Version (P : State Ω I) (μ : Measure Ω) where
  rho : Ω → Mat I
  integrable : Integrable rho μ
  strong : StronglyMeasurable rho
  positive : ∀ ω, 0 ≤ rho ω
  recover : ∀ s, MeasurableSet s → (∫ ω in s, rho ω ∂μ) = P.op s

theorem version_exists [SigmaFinite μ] (h : P.law ≪ μ) : Nonempty (Version P μ) := by
  let φ : Mat I ≃⋆ₐ[ℂ] Op (EuclideanSpace ℂ I) := Matrix.toEuclideanCLM
  let L := φ.toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv
  let T := P.op.mapRange L.toLinearEquiv.toLinearMap.toAddMonoidHom L.continuous
  have he (s : Set Ω) : T s = φ (P.op s) := rfl
  obtain ⟨R,hR,hs,hp,hv⟩ := Feedback.measurable_positive (ν := μ) T
    (fun s hs hz => by rw [he,P.absolutely hs (h hz),map_zero])
    (fun s hs => map_nonneg φ (P.positive s hs))
  refine ⟨fun ω => L.symm (R ω),L.symm.toContinuousLinearMap.integrable_comp hR,
    L.symm.continuous.comp_stronglyMeasurable hs,fun ω => map_nonneg φ.symm (hp ω),?_⟩
  intro s hs
  rw [L.symm.integral_comp_comm,hv s hs]
  exact L.symm_apply_apply _

theorem common (P Q : State Ω I) :
    Nonempty (Version P (P.law + Q.law)) ∧ Nonempty (Version Q (P.law + Q.law)) := by
  constructor
  · exact version_exists (Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right (bot_le : 0 ≤ Q.law)))
  exact version_exists (Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left (bot_le : 0 ≤ P.law)))

theorem Version.total (D : Version P μ) : (∫ ω, D.rho ω ∂μ) = P.op Set.univ := by
  simpa only [setIntegral_univ] using D.recover Set.univ MeasurableSet.univ

#print axioms common
#print axioms Version.total

end Cq
end QuantumLearning.Control
