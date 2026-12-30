import ResetBridgePriorSimple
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

def measuredRisk (q : Coordinates d κ) (p : Mat d → Measure W) (t : W → κ → ℝ) (x : κ → ℝ) :=
  ∫ y, loss (t y) x ∂p (coord q x)

def measuredBayes (s : Split D d) (q : Coordinates d κ) (h : ℝ)
    (p : Mat d → Measure W) (t : W → κ → ℝ) :=
  ∫ x in box κ h, density s q h x * measuredRisk q p t x

omit [DecidableEq κ] in
theorem loss_meas (ht : Measurable t) (x : κ → ℝ) : Measurable (fun y => loss (t y) x) := by
  have hc : Continuous (fun z : κ → ℝ => loss z x) := by
    unfold loss
    fun_prop
  exact hc.measurable.comp ht

theorem Measured.approx (hp : Measured q p L)
    (ht : Measurable t) (hb : ∀ y, t y ∈ box κ M)
    (h : ℝ) (he : 0 < ε) :
    ∃ (Ω : Type) (_ : Fintype Ω) (a : Mat d → Ω → ℝ) (v : Ω → κ → ℝ),
      Regular q a L ∧ ∀ x ∈ box κ h, Admissible (coord q x) →
        Integrable (fun y => loss (t y) x) (p (coord q x)) ∧
        |measuredRisk q p t x - risk q a v x| ≤ ε := by
  obtain ⟨I,_,u,b,hu,hb'⟩ := round ht hb h he
  obtain ⟨Ω,_,a,v,ha,hv⟩ := hp.finite I u hu
  refine ⟨Ω,inferInstance,a,b ∘ v,ha,?_⟩
  intro x hx hph
  let : IsProbabilityMeasure (p (coord q x)) := hp.normalized _ hph
  have he' := close_integrals (μ := p (coord q x)) hu (fun i => loss (b i) x)
    (loss_meas ht x) (fun y => hb' y x hx)
  rw [hv _ hph (fun i => loss (b i) x)] at he'
  exact he'

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.loss_meas
#print axioms QuantumLearning.Reset.CosinePrior.Measured.approx
