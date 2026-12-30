import ReceiverDecisionCompact

/-!
# Averages of the same background under both hypotheses
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype A]

def meets (R : Sensor E A) (e : E) (N : Submodule ℝ E) (G : Set (Pair A)) :=
  ∀ x ∈ N, (R.law x,R.law (x+e)) ∈ G

variable {R : Sensor E A} {e z : E} {N : Submodule ℝ E} {G : Set (Pair A)}

theorem adjacent (R : Sensor E A) (e z : E) (i : ℕ) :
    Real.cos (clip ‖e-z‖) ≤ affinity (R.law ((i+1:ℕ) • z)) (R.law (i • z+e)) := by
  have h := affinity_bound R ((i+1:ℕ) • z) (i • z+e)
  rw [succ_nsmul,add_sub_add_left_eq_sub,norm_sub_rev] at h
  rwa [succ_nsmul]

theorem translated (hc : Convex ℝ G) (h : meets R e N G)
    {a : ℝ} (ha : ∀ y ∈ G, Valid y → affinity y.1 y.2 ≤ a) (hz : z ∈ N) :
    Real.cos (clip ‖e-z‖) ≤ a := by
  let p (i : ℕ) := R.law (i • z)
  let q (i : ℕ) := R.law (i • z+e)
  have hp (i : ℕ) : Law (p i) := R.normalized _
  have hq (i : ℕ) : Law (q i) := R.normalized _
  have hg (i : ℕ) : (p i,q i) ∈ G := h _ (N.nsmul_mem hz i)
  apply arbitrary_count
  intro n hn
  have hm := ha _ (average_in hc hg hn) ⟨mean_valid hp hn,mean_valid hq hn⟩
  exact (mean_affinity (fun i => hp (i+1)) hq (adjacent R e z) hn).trans
    ((shifted_affinity hp hq hn).trans (add_le_add hm le_rfl))

def separation (e : E) (N : Submodule ℝ E) := clip (Metric.infDist e (N : Set E))

theorem angle_range (e : E) (N : Submodule ℝ E) :
    0 ≤ separation e N ∧ separation e N ≤ π/2 :=
  ⟨le_min Metric.infDist_nonneg (by positivity),min_le_right _ _⟩

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.adjacent
#print axioms QuantumLearning.Receiver.Decision.translated
#print axioms QuantumLearning.Receiver.Decision.angle_range

