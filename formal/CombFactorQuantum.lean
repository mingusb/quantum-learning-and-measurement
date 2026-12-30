import CombFactorTheorem
import CombFactorFejerRiesz

/-!
# Minimum cost of programming continuous causal Choi responses

These statements combine the polynomial spectral factorization with
the approximation and converse arguments. The only synthesis hypotheses
are the causal equations, positivity, continuity, positive port dimensions,
and finiteness of the prescribed dual value. Costs are charged on each
reference path at the analytic gates.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder Topology ComplexConjugate

variable {P : List Port} {κ : ℝ} {J : Response P}

theorem polynomial_synthesis (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (ht : TrigMatrix J.top)
    (hp : ∀ z ∈ boundary, (J.top z).PosDef) :
    ∃ c : Circuit P, c.Inner ∧
      Set.EqOn c.response.top J.top boundary ∧
      (∀ {G} (t : Tester P G), IsLUB (dualValues κ t.F J.top) (t.cost κ c)) ∧
      IsLUB (allDualValues κ J) (worstCost κ c) ∧
      IsLeast (attainable κ J) (worstCost κ c) := by
  obtain ⟨f⟩ := all_factors matrixFejerRiesz J ha ho h ht hp
  have hm := f.minimax h hk ha
  refine ⟨f.synthesize, f.inner h, ?_, fun t => ((f.optimal h hk).2.2 t).2.1, hm⟩
  intro z hz
  rw [Circuit.response_top]
  exact (f.realize h).2 z (mem_boundary.mp hz)

/-- A single sequence for all testers, with simultaneous convergence of
the individual costs and attainment of the minimum worst-tester limit. -/
theorem quantum_minimum (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef)
    (hb : BddAbove (allDualValues κ J)) :
    ∃ (d : ℕ → Circuit P) (a : ℝ), (∀ n, (d n).Inner) ∧
      TendstoUniformlyOn (fun n => (d n).response.top) J.top atTop boundary ∧
      (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ {G} (t : Tester P G),
        |t.cost κ (d n) - dualCost κ t.F J.top| < ε) ∧
      Tendsto (fun n => worstCost κ (d n)) atTop (𝓝 a) ∧
      IsLUB (allDualValues κ J) a ∧ IsLUB (individualCosts κ J) a ∧
      IsLeast (attainable κ J) a := by
  obtain ⟨b, hb'⟩ := hb
  obtain ⟨d, a, hd, hu, hp, hc⟩ := continuous_minimax matrixFejerRiesz hk ha ho h hj hs
    (fun F hf => ⟨b, fun _ hx => hb' ⟨F, hf, hx⟩⟩)
  refine ⟨d, a, hd, hu, ?_, hc⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hp ε hε] with n hn
  intro G t
  rw [(hd n).price_eq, ← Real.dist_eq, dist_comm]
  exact hn t.F t.mem

theorem quantum_finite (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef) :
    BddAbove (allDualValues κ J) ↔ (attainable κ J).Nonempty :=
  finite_iff_attainable matrixFejerRiesz hk ha ho h hj hs

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.polynomial_synthesis
#print axioms QuantumLearning.CombFactor.quantum_minimum
#print axioms QuantumLearning.CombFactor.quantum_finite

