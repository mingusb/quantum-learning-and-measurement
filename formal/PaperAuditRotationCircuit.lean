import PaperAuditRotationLimits

/-!
# Noisy list recovery against whole sequential circuits
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Rotations

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra

open QuantumLearning.Reset.Ports

theorem channel (A : Label → Mat GateTetra.Port) (ha : ∀ j, Channel (A j))
    (f : Label → ℝ) (hf : ∀ j, f j ∈ Icc (0:ℝ) 0.000005) (j : Label) :
    Channel (atRate A f j) :=
  mixed_valid j (ha j) (by linarith [(hf j).2]) (by linarith [(hf j).1])

theorem whole_list
    (A B : ℕ → Label → Mat GateTetra.Port) (hA : ∀ m j, Channel (A m j)) (hB : ∀ m j, Channel (B m j))
    (f g : ℕ → Label → ℝ) (hf : ∀ m j, f m j ∈ Icc (0:ℝ) 0.000005)
    (hg : ∀ m j, g m j ∈ Icc (0:ℝ) 0.000005) :
    let X := fun m j => atRate (A m) (f m) j ⊗ₖ atRate (B m) (g m) j
    (∀ m, admissibleOn single (built effect : Panel (10000*m))) ∧
    Tendsto (fun m => pass (X m) (built effect : Panel (10000*m)) m) atTop (𝓝 1) ∧
      ∀ p : ∀ m, Report (10000*m), (∀ m, runLab (p m)) →
        Tendsto (fun m => boxRate (p m) (atRate (A m) (f m)) (atRate (B m) (g m)) m)
          atTop (𝓝 0) := by
  have H := limits (fun m => smaller_faults (A m) (B m) (hA m) (hB m)
    (f m) (g m) (hf m) (hg m)) (fun _ => by norm_num)
  refine ⟨fun _ => joint_list _,H.1,?_⟩
  intro p hp
  choose E he hl using fun m => lab_law (hp m)
  refine (H.2 E he).congr ?_
  intro m
  exact (hl m _ _ (channel _ (hA m) _ (hf m)) (channel _ (hB m) _ (hg m)) m).symm

end QuantumLearning.PaperAudit.Rotations

#print axioms QuantumLearning.PaperAudit.Rotations.channel
#print axioms QuantumLearning.PaperAudit.Rotations.whole_list
