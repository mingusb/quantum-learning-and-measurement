import GateTetraReaderTolerance

/-!
# Thresholds for recorded circuits and effects
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
open QuantumLearning.Reset.Ports

variable {n : ℕ}

theorem recorded_threshold (n : ℕ) :
    (∀ x ∈ recordedScores n, x < 1/2) ↔ 4474 ≤ n := by
  rw [← crossing]
  have h := physical_list_optimum n
  exact ⟨fun he => he _ h.1,fun he _ hx => (h.2 hx).trans_lt he⟩

theorem variable_rates (A B : Label → Mat Port) (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (f g : Label → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 0.000005)
    (hg : ∀ j, g j ∈ Set.Icc (0:ℝ) 0.000005) (m : ℕ) :
    let X := fun j => atRate A f j ⊗ₖ atRate B g j
    (1 - (0.56:ℝ)^m ≤ pass X (built effect : Panel (10000*m)) m) ∧
    (∀ E : Panel (10000*m), admissibleOn memory E → pass X E m ≤ (0.93:ℝ)^m) ∧
    ∀ p : Report (10000*m), runLab p →
      boxRate p (atRate A f) (atRate B g) m ≤ (0.93:ℝ)^m := by
  have hx := smaller_faults A B hA hB f g hf hg
  have hs : (0.99999:ℝ) ≤ 0.999995*0.999995 := by norm_num
  refine ⟨joint_accuracy hx hs m,fun _ he => ordinary_accuracy hx hs m he,?_⟩
  intro p hp
  obtain ⟨ha,ea⟩ := diluted_valid A hA f hf
  obtain ⟨hb,eb⟩ := diluted_valid B hB g hg
  rw [ea,eb]
  exact recorded_faults hp _ _ ha hb le_rfl (by norm_num)

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.recorded_threshold
#print axioms QuantumLearning.GateTetra.variable_rates

