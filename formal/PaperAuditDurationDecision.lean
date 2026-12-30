import PaperAuditDurationCurve

/-!
# Near guessing versus near certainty on the very same inventory
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.PaperAudit.Durations

open QuantumLearning.GatePair

set_option maxHeartbeats 850000
variable {z ε : ℝ}

open QuantumLearning.ResetInventory Endpoint

/-- For any common positive tolerance, all sufficiently large budgets have
a repeated phase pair with the stated gap. The gates may change with m.
The declared side may keep a quantum archive, the stopping side keeps none. -/
theorem gap {η : ℝ} (he : 0 < ε) (ha : 0 < η) :
    ∃ z : ℝ, 0 < z ∧ ∀ᶠ m : ℕ in atTop,
      let S := Setup.repeated z m
      let γ := angle z m (canonical.schedule m)
      0 < γ.θ ∧ γ.θ < η ∧ S.Repeated γ ∧ Tree.exactCalls m S.tree ∧
      (∀ l, l ∈ S.tree.durations ↔ l.Perm (inventory m (canonical.schedule m))) ∧
      (∀ v, S.general true true Tree.prior v → (1+v)/2 < 1/2 + ε) ∧
      (∃ v, S.qubits false false Tree.prior v ∧ 1 - ε < (1+v)/2) := by
  obtain ⟨z,hz,hc⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (curve_limit.eventually (lt_mem_nhds (show 1 - 2 * ε < 1 by linarith)))).exists
  refine ⟨z,hz,?_⟩
  have hd := (declared_limit hz.le false true).eventually
    (gt_mem_nhds (show 0 < 2*ε by linarith))
  have hs := (Setup.simultaneous hz.le true false false true).2.eventually
    (lt_mem_nhds (show 1-2*ε < Tree.curve z from hc))
  have hp : ∀ᶠ m in atTop, 0 < (angle z m (canonical.schedule m)).θ := by
    filter_upwards [chosen canonical hz.le, attempts_pos] with m h1 h2
    rw [h1]
    exact div_pos hz (mul_pos (Real.sqrt_pos.mpr h2) (canonical.schedule m).positive)
  have hn := (angle_limit canonical hz.le).eventually (gt_mem_nhds ha)
  filter_upwards [hp,hn,Setup.repeated_exact z, hd, hs] with m hp hn he hd hs
  simp only [Setup.performance_eq] at hd hs
  refine ⟨hp,hn,Setup.repeated_gates z m,he, Setup.repeated_permutations z m, ?_, ?_⟩
  · intro v hv
    have hv' : v ≤ (Setup.repeated z m).tree.value true true Tree.prior :=
      ((Setup.repeated z m).optimal true true Tree.prior).1.2 hv
    linarith
  · exact ⟨_,((Setup.repeated z m).optimal false false Tree.prior).2.1,by linarith⟩

end QuantumLearning.PaperAudit.Durations

#print axioms QuantumLearning.PaperAudit.Durations.gap
