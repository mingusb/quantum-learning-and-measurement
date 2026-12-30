import LearnBridgeFockInterval

/-!
# Strong convergence and intertwining on intervals away from zero
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
namespace Tower
variable (T : Tower H a) {s : ℝ}

theorem travel_limit (hs : 0 ≤ s) (ht : s ≤ t) (v : H) :
    Tendsto (fun k => evolve (T.drive k) s t v) atTop (𝓝 (T.travel s t v)) := by
  have hu : Tendsto (fun k => star (T.approx k s) v) atTop (𝓝 (star (T.propagator s) v)) := by
    rw [T.adjoint hs,propagator,dite_eq_left hs]
    exact T.strong_backward hs v
  have hv := T.converges (hs.trans ht) (star (T.propagator s) v)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp hu _ (half_pos he),
    Metric.tendsto_nhds.mp hv _ (half_pos he)] with k hk hk'
  rw [T.finite_travel hs ht]
  change dist (T.approx k t (star (T.approx k s) v))
    (T.propagator t (star (T.propagator s) v)) < _
  refine (dist_triangle _ (T.approx k t (star (T.propagator s) v)) _).trans_lt ?_
  rw [T.approx_dist k (hs.trans ht)]
  exact (add_lt_add hk hk').trans_eq (add_halves ε)

theorem travel_move (S : Tower F b) (W : H →L[ℂ] F)
    (hs : 0 ≤ s) (ht : s ≤ t)
    (hw : ∀ k u, u ∈ Set.Ico s t → ∀ x, W (T.drive k u x) = S.drive k u (W x))
    (v : H) :
    W (T.travel s t v) = S.travel s t (W v) := by
  refine tendsto_nhds_unique ((W.continuous.tendsto _).comp (T.travel_limit hs ht v)) ?_
  exact (S.travel_limit hs ht (W v)).congr' (Eventually.of_forall fun k =>
    (evolve_intertwine (T.bounded k) (S.bounded k) ht W (hw k) v).symm)

#print axioms travel_limit
#print axioms travel_move

end Tower
end Boson
end QuantumLearning.Stationary
