import ResetBridgePriorRound
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {p : Mat d → Measure W} {L M : ℝ} {t : W → κ → ℝ}

variable {u : W → I} {μ : Measure W}
open Finset

theorem by_fibre (μ : Measure W) [IsProbabilityMeasure μ]
    (hu : ∀ i, MeasurableSet {y | u y = i}) (f : I → ℝ) :
    Integrable (fun y => f (u y)) μ ∧
    (∫ y, f (u y) ∂μ) = ∑ i, μ.real {y | u y = i} * f i := by
  classical
  let F (i : I) := ({y | u y = i} : Set W).indicator (fun _ => f i)
  have hi (i : I) : Integrable (F i) μ := (integrable_const _).indicator (hu i)
  have he : (fun y => f (u y)) = fun y => ∑ i, F i y := by
    funext y
    simp [F,Set.indicator]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact sum_congr rfl fun i _ => by
    unfold F
    rw [integral_indicator (hu i),setIntegral_const,smul_eq_mul]

theorem close_integrals [IsProbabilityMeasure μ] (hu : ∀ i, MeasurableSet {y | u y = i})
    (f : I → ℝ) {g : W → ℝ} (hg : Measurable g)
    (he : ∀ y, |g y - f (u y)| < ε) :
    Integrable g μ ∧ |(∫ y, g y ∂μ) - (∫ y, f (u y) ∂μ)| ≤ ε := by
  have hi := (by_fibre μ hu f).1
  have hb : ∀ᵐ y ∂μ, ‖g y - f (u y)‖ ≤ ε := Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]
    exact (he y).le
  have hs : Integrable (fun y => g y - f (u y)) μ :=
    Integrable.of_bound (hg.aestronglyMeasurable.sub hi.aestronglyMeasurable) ε hb
  have hgg : Integrable g μ := by
    simpa only [Pi.add_def, sub_add_cancel] using hs.add hi
  refine ⟨hgg,?_⟩
  rw [← integral_sub hgg hi,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const hb).trans_eq (by rw [probReal_univ,mul_one])

structure Measured (q : Coordinates d κ) (p : Mat d → Measure W) (L : ℝ) : Prop where
  normalized : ∀ H, Admissible H → IsProbabilityMeasure (p H)
  finite : ∀ (I : Type) [Fintype I] (u : W → I), (∀ i, MeasurableSet {y | u y = i}) →
    ∃ (Ω : Type) (_ : Fintype Ω) (a : Mat d → Ω → ℝ) (v : Ω → I),
      Regular q a L ∧ ∀ H, Admissible H → ∀ f : I → ℝ,
        (∫ y, f (u y) ∂p H) = ∑ z, a H z * f (v z)

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.by_fibre
#print axioms QuantumLearning.Reset.CosinePrior.close_integrals
