import ReceiverDecisionEnergy

/-!
# One coherent phase setting for every finite decision with a shared background
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Type u} [Fintype A] {N : Submodule ℝ E} {e : E}

theorem achieve (L : Phase E) (hn : Rejects L N) (he : L.eval e = separation e N)
    (p : Pair A) (hp : Valid p) (ha : Real.cos (separation e N) ≤ affinity p.1 p.2) :
    ∃ M : Readout A, ∀ x ∈ N,
      ((coherent L M).law x,(coherent L M).law (x+e)) = p := by
  obtain ⟨M,h₀,h₁⟩ := realize hp.1 hp.2 ha (angle_range e N).1 (angle_range e N).2
  refine ⟨M,fun x hx => ?_⟩
  obtain ⟨u,v⟩ := constant_phase L hn e hx
  rw [coherent_law,coherent_law,u,v,he,h₀,h₁]

theorem alternatives (L : Phase E) (hn : Rejects L N) (he : L.eval e = separation e N)
    {G : Set (Pair A)} (hc : Convex ℝ G) (hg : IsClosed G) :
    ((∃ R : Sensor E A, meets R e N G) ↔
      ∃ p ∈ G, Valid p ∧ Real.cos (separation e N) ≤ affinity p.1 p.2) ∧
    ((∃ R : Sensor E A, meets R e N G) ↔
      ∃ M : Readout A, meets (coherent L M) e N G) := by
  have hb : (∃ p ∈ G, Valid p ∧ Real.cos (separation e N) ≤ affinity p.1 p.2) →
      ∃ M : Readout A, meets (coherent L M) e N G := by
    rintro ⟨p,hp,hv,ha⟩
    obtain ⟨M,hM⟩ := achieve L hn he p hv ha
    exact ⟨M,fun x hx => (hM x hx).symm ▸ hp⟩
  have hf : (∃ M : Readout A, meets (coherent L M) e N G) →
      ∃ R : Sensor E A, meets R e N G := fun ⟨M,hM⟩ => ⟨coherent L M,hM⟩
  have hu : (∃ R : Sensor E A, meets R e N G) →
      ∃ p ∈ G, Valid p ∧ Real.cos (separation e N) ≤ affinity p.1 p.2 :=
    fun ⟨_,h⟩ => common_background hc hg h
  exact ⟨⟨hu,hf ∘ hb⟩,⟨hb ∘ hu,hf⟩⟩

theorem one_qubit (e : E) (N : Submodule ℝ E) :
    ∃ L : Phase E, Rejects L N ∧ L.eval e = separation e N ∧
      ∀ (A : Type u) [Fintype A] (G : Set (Pair A)), Convex ℝ G → IsClosed G →
      ((∃ R : Sensor E A, meets R e N G) ↔ ∃ M : Readout A, meets (coherent L M) e N G) := by
  obtain ⟨L,hn,he⟩ := choose_phase e N
  exact ⟨L,hn,he,fun _ _ _ hc hg => (alternatives L hn he hc hg).2⟩

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.achieve
#print axioms QuantumLearning.Receiver.Decision.alternatives
#print axioms QuantumLearning.Receiver.Decision.one_qubit

