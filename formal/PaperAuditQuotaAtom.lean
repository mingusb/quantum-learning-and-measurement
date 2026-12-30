import PaperAuditQuotaSpread

/-!
# A variance bound on the largest point mass
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {N : ℕ} {p : ℕ → ℝ} {M : ℝ}

/-- A bound on the largest atom in terms of the variance, sharp for the
uniform law on consecutive integers. -/
theorem atom_bound (hp : ∑ i ∈ range N, p i = 1)
    (h : ∀ i < N, p i ∈ Set.Icc (0:ℝ) M) :
    1 ≤ (12 * variance p N + 1) * M ^ 2 := by
  have hc : (∑ i ∈ range N, p i ^ 3) ≤ M^2 := by
    calc
      _ ≤ ∑ i ∈ range N, p i * M^2 := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨h₀,hm⟩ := h i (mem_range.mp hi)
        rw [show p i ^ 3 = p i * p i ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hm 2) h₀
      _ = _ := by rw [← sum_mul,hp,one_mul]
  have ht := mark_identity hp
  simp only [sum_add_distrib, mul_assoc, ← mul_sum] at ht
  linarith only [ht,hc,variance_contraction hp h]

theorem atom_sqrt (hp : ∑ i ∈ range N, p i = 1)
    (h : ∀ i < N, p i ∈ Set.Icc (0:ℝ) M) (hm : 0 ≤ M)
    {q : ℝ} (hq : 0 ≤ q) (hv : variance p N ≤ q) :
    1 ≤ Real.sqrt (12 * q + 1) * M := by
  have hq' : 0 ≤ 12 * q + 1 := by positivity
  have hh := (atom_bound hp h).trans
    (mul_le_mul_of_nonneg_right (show 12 * variance p N + 1 ≤ 12 * q + 1 by linarith)
      (sq_nonneg M))
  have hv' : (1:ℝ)^2 ≤ (Real.sqrt (12 * q + 1) * M)^2 := by
    rwa [one_pow, mul_pow, Real.sq_sqrt hq']
  nlinarith only [hv',show 0 ≤ Real.sqrt (12 * q + 1) * M by positivity]

#print axioms atom_bound
#print axioms atom_sqrt
end QuantumLearning.PaperAudit.Quota
