import PaperAuditQuotaComparison
import GateTetraReaderPanel

/-!
# A quota bound for a circuit that can interleave all devices
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

open Set Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker
open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra QuantumLearning.Reset.Ports

variable {n m : ℕ}

/-- An upper bound on a quota event for a joint test. Devices are independent.
The candidate answers can have arbitrary correlations. -/
theorem charge_quota {E : Panel n} {X : Label → Mat Space} {s : ℝ}
    (he : admissibleOn memory E) (h : channelFault X s) (m : ℕ)
    (v : ℝ) (hv : v ∈ Ioc (0:ℝ) 1) :
    v^m * pass X E m ≤ (1-s*(1-optimum)+s*(1-optimum)*v)^n := by
  have hu := cost_moment h he hv.1 hv.2
  rw [show v + (1-v)*rate s = 1-s*(1-optimum)+s*(1-optimum)*v by unfold rate; ring] at hu
  refine le_trans (expectation_bound h he.1 _ _ _ ?_) hu
  intro d
  split
  next hd => rw [mul_one]; exact pow_le_pow_of_le_one hv.1.le hv.2 hd
  next => rw [mul_zero]; exact pow_nonneg hv.1.le d

theorem single_binomial_bound {E : Panel n} {X : Label → Mat Space} {s : ℝ}
    (he : admissibleOn memory E) (h : channelFault X s) (hs : 0 < s) (hm : 0 < m) :
    ∃ k ≤ n, k ≤ m ∧
      pass X E m ≤ Real.sqrt (12*m+1) * mass n (s*(1-optimum)) k := by
  have he' : 0 < 1-optimum := by linarith only [error_bounds.1]
  have hc : s*(1-optimum) < 1 := by
    have hh := rate_pos h
    unfold rate at hh
    linarith
  exact comparison hm ⟨mul_pos hs he',hc⟩ (charge_quota he h m)

abbrev ideal (j : Label) := choiOp (gate j)

theorem recorded_upper {p : Report n} (hp : runLab p) (m : ℕ) :
    ∃ k ≤ n, k ≤ m ∧ boxRate p ideal ideal m ≤
      Real.sqrt (12*m+1) * ((n.choose k : ℝ) * (1-optimum)^k * optimum^(n-k)) := by
  rcases m.eq_zero_or_pos with rfl|hm
  · refine ⟨0,Nat.zero_le _,le_rfl,?_⟩
    simpa [ideal] using recorded_circuit hp
  obtain ⟨E,he,hl⟩ := lab_law hp
  have hv : ∀ j, Channel (ideal j) := fun j => unitary_channel _ (gate_valid j)
  rw [hl _ _ hv hv]
  obtain ⟨k,hk,hl',hu⟩ := single_binomial_bound he clean one_pos hm
  refine ⟨k,hk,hl',?_⟩
  change pass guess E m ≤ _
  simpa only [mass, one_mul, sub_sub_cancel] using hu

#print axioms charge_quota
#print axioms single_binomial_bound
#print axioms recorded_upper
end QuantumLearning.PaperAudit.Quota
