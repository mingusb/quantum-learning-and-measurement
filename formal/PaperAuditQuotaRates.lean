import PaperAuditQuotaNoise
import PaperAuditRotationEvery

/-!
# A million devices with up to a hundred mistakes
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

open QuantumLearning.PaperAudit.Rotations

variable {X : Label → Mat Space} {s : ℝ}

theorem all_lengths (h : channelFault X s) (hs : 0.99999 ≤ s) (n : ℕ) :
    1 - pass X (built effect : Panel n) (n/10000) ≤ (0.246:ℝ)^(n/10000+1) ∧
    ∀ E : Panel n, admissibleOn memory E → pass X E (n/10000) ≤ (0.895:ℝ)^(n/10000) := by
  refine ⟨?_,fun _ he => sequential_bound h hs he (Nat.mul_div_le _ _)⟩
  apply le_of_mul_le_mul_left _ (show 0 < (10:ℝ)^(n/10000+1) by positivity)
  rw [← mul_pow]
  exact tester_bound h hs (by omega) _

theorem full_blocks (h : channelFault X s) (hs : 0.99999 ≤ s) (m : ℕ) :
    1 - pass X (built effect : Panel (10000*m)) m ≤ (0.246:ℝ)^m / 10 ∧
    ∀ E : Panel (10000*m), admissibleOn memory E → pass X E m ≤ (0.895:ℝ)^m := by
  refine ⟨?_,fun _ he => sequential_bound h hs he le_rfl⟩
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (10:ℝ)^m by positivity)
  have h₀ := tester_bound h hs (n:=10000*m) (q:=m) le_rfl m
  rw [pow_succ, mul_pow] at h₀
  exact le_trans (le_of_eq (by ring)) h₀

theorem circuit_rates (m : ℕ)
    (A B : Label → Mat GateTetra.Port) (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (f g : Label → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 0.000005)
    (hg : ∀ j, g j ∈ Set.Icc (0:ℝ) 0.000005) :
    let X := fun j => atRate A f j ⊗ₖ atRate B g j
    admissibleOn single (built effect : Panel (10000*m)) ∧
    1 - pass X (built effect : Panel (10000*m)) m ≤ (0.246:ℝ)^m / 10 ∧
    ∀ p : Report (10000*m), runLab p →
      boxRate p (atRate A f) (atRate B g) m ≤ (0.895:ℝ)^m := by
  have H := full_blocks (smaller_faults A B hA hB f g hf hg) (by norm_num) m
  refine ⟨joint_list _,H.1,?_⟩
  intro p hp
  obtain ⟨E,he,hl⟩ := lab_law hp
  rw [hl _ _ (channel A hA f hf) (channel B hB g hg)]
  exact H.2 _ he

private lemma numerical_rates (m : ℕ) (x y : ℝ)
    (hx : (0.246:ℝ)^m/10 < x) (hy : (0.895:ℝ)^m < y)
    (A B : Label → Mat GateTetra.Port) (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (f g : Label → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 0.000005)
    (hg : ∀ j, g j ∈ Set.Icc (0:ℝ) 0.000005) :
    let X := fun j => atRate A f j ⊗ₖ atRate B g j
    admissibleOn single (built effect : Panel (10000*m)) ∧
    1 - pass X (built effect : Panel (10000*m)) m < x ∧
    ∀ p : Report (10000*m), runLab p →
      boxRate p (atRate A f) (atRate B g) m < y := by
  obtain ⟨h₁,h₂,h₃⟩ := circuit_rates m A B hA hB f g hf hg
  exact ⟨h₁,h₂.trans_lt hx,fun p hp => (h₃ p hp).trans_lt hy⟩

/-- Rates may depend on the call and on the label. Earlier outcomes may
influence the order in which the circuit calls the million devices. -/
theorem million_calls
    (A B : Label → Mat GateTetra.Port) (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (f g : Label → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 0.000005)
    (hg : ∀ j, g j ∈ Set.Icc (0:ℝ) 0.000005) :
    let X := fun j => atRate A f j ⊗ₖ atRate B g j
    admissibleOn single (built effect : Panel (10000*100)) ∧
    1 - pass X (built effect : Panel (10000*100)) 100 < (2:ℝ)/10^62 ∧
    ∀ p : Report (10000*100), runLab p →
      boxRate p (atRate A f) (atRate B g) 100 < (1:ℝ)/65000 :=
  numerical_rates 100 _ _ million_discount.2 million_discount.1 A B hA hB f g hf hg

#print axioms all_lengths
#print axioms full_blocks
#print axioms circuit_rates
#print axioms million_calls
end QuantumLearning.PaperAudit.Quota
