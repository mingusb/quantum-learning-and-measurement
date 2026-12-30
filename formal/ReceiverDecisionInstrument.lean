import ReceiverDecisionSequence

/-!
# Finite measurements of the joint state after the last exposure
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal

variable {A F E : Type*} [Fintype A] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

structure Instrument (H F A : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype A] where
  op : A → H →ₗ[ℂ] F
  total : ∀ u : H, (∑ i, ‖op i u‖^2) = ‖u‖^2

def outcome (M : Instrument H F A) (u : H) (i : A) := ‖M.op i u‖^2

theorem outcome_law (M : Instrument H F A) (u : H) (hu : ‖u‖ = 1) : Law (outcome M u) := by
  refine ⟨fun _ => sq_nonneg _,?_⟩
  simp only [outcome,M.total,hu,one_pow]

theorem outcome_distance (M : Instrument H F A) (u v : H) :
    ‖root (outcome M u) - root (outcome M v)‖ ≤ ‖u-v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,← M.total]
  apply Finset.sum_le_sum
  intro i _
  simp only [PiLp.sub_apply,root,outcome,Real.sqrt_sq (norm_nonneg _),
    map_sub,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2

variable [NormedAddCommGroup E] {f : E → H}

def experiment (r : Run E H f (fun x y => ‖x-y‖)) (M : Instrument H F A) : Sensor E A where
  law x := outcome M (f x)
  normalized x := outcome_law M _ ((run_bound r).1 x)
  chord x y := (outcome_distance M (f x) (f y)).trans ((run_bound r).2 x y)

theorem experiment_condition [NormedSpace ℝ E] (r : Run E H f (fun x y => ‖x-y‖))
    (M : Instrument H F A) {N : Submodule ℝ E} {e : E} {G : Set (Pair A)}
    (hc : Convex ℝ G) (hg : IsClosed G) (h : meets (experiment r M) e N G) :
    ∃ p ∈ G, Valid p ∧ Real.cos (separation e N) ≤ affinity p.1 p.2 := by
  obtain ⟨L,hN,he⟩ := choose_phase e N
  exact (alternatives L hN he hc hg).1.mp ⟨_,h⟩

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.outcome_law
#print axioms QuantumLearning.Receiver.Decision.outcome_distance
#print axioms QuantumLearning.Receiver.Decision.experiment_condition

