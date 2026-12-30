import PaperAuditRotationBounds

/-!
# The two asymptotic probabilities in the abstract

The tester and the replacement channels may be chosen separately for
each list size. The sequential answers need not have independent errors.
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Rotations

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra

variable {X : ℕ → Label → Mat Space} {s : ℕ → ℝ}

theorem limits (h : ∀ m, channelFault (X m) (s m)) (hs : ∀ m, 0.99999 ≤ s m) :
    Tendsto (fun m => pass (X m) (built effect : Panel (10000*m)) m) atTop (𝓝 1) ∧
      ∀ E : ∀ m, Panel (10000*m), (∀ m, admissibleOn memory (E m)) →
        Tendsto (fun m => pass (X m) (E m) m) atTop (𝓝 0) := by
  constructor
  · have ht : Tendsto (fun m : ℕ => 1 - (0.56:ℝ)^m) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0:ℝ) ≤ 0.56) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun m => joint_accuracy (h m) (hs m) m)
      (fun m => pass_le (h m) (joint_list _) (fun j => ((h m).2.2 j).1) m)
  · intro E he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 0.93) (by norm_num))
      (fun m => pass_nonneg (h m) (he m).1 m)
      (fun m => ordinary_accuracy (h m) (hs m) m (he m))

end QuantumLearning.PaperAudit.Rotations

#print axioms QuantumLearning.PaperAudit.Rotations.limits
