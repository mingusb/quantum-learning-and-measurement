import PaperAuditProcessQuota
import PaperAuditMProcessLaw

/-!
# The same one-device measurement for every list and error allowance
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

open PaperAudit.Quota
variable [Nonempty D] [Nonempty L] {A F : L → Mat D} {n : ℕ} {H : Sheet D L n}

/-- An attainable optimum simultaneously maximizes all the list moments. -/
theorem best (hv : traceless V) (ha : source V A) :
    ∃ F, test V F ∧ 0 < score A F ∧ score A F ≤ 1 ∧
      score A F ∈ upperBounds (values V A) := by
  obtain ⟨p,F,Y,hp,hu,hF,hfp,hY,hd⟩ := optimum hv ha
  refine ⟨F,hF,hfp.symm ▸ hp,hfp.symm ▸ hu,?_⟩
  rintro _ ⟨G,hG,rfl⟩
  rw [hfp,← mul_one p,← (tester_iff hG.2.1).mp hG.2 _ hY, pair_sum, mul_sum]
  apply sum_le_sum
  intro j _
  have h := rp_nonneg (hG.1 j) (hd j)
  have hs (B C : Mat D) : rp (G j) (B-C) = rp (G j) B - rp (G j) C := by
    simp [rp,mul_sub]
  rwa [hs, rp_smul, sub_nonneg, rp_comm (G j), rp_comm (G j)] at h

variable [DecidableEq L]

/-- Every quota, including the endpoints and perfect one-device reading. -/
theorem all_quotas (hv : traceless V) (ha : source V A) (hh : valid V H)
    (hf : test V F) (hp : 0 < score A F) (hu : score A F ∈ upperBounds (values V A))
    (m : ℕ) : pass A H m ≤ Real.sqrt (12*m+1) * pass A (copies (n := n) F) m := by
  have hG : 1 ≤ Real.sqrt (12*m+1) := by
    rw [Real.one_le_sqrt]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  rcases (score_le ha hf).eq_or_lt with h | h
  · refine (pass_le_one hv ha hh m).trans (hG.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) ?_))
    simpa [pass,mass,h] using copies_ge_mass ha hf (n:=n) (Nat.zero_le m)
  obtain ⟨j,_,hj,hu'⟩ := upper_quota hv ha hh hu ⟨hp,h⟩ m
  exact hu'.trans (mul_le_mul_of_nonneg_left (copies_ge_mass ha hf hj)
    (Real.sqrt_nonneg _))

/-- Fix the test once, before the length, error allowance, and inspection rate. -/
theorem universal (hv : traceless V) (ha : source V A) :
    ∃ F, test V F ∧ 0 < score A F ∧ score A F ≤ 1 ∧
      score A F ∈ upperBounds (values V A) ∧
      ∀ n : ℕ, valid V (copies (n := n) F) ∧
        ∀ H : Sheet D L n, valid V H →
        (∀ v ∈ Set.Icc (0:ℝ) 1,
          expected A H (fun k => v^k) ≤ expected A (copies (n := n) F) (fun k => v^k) ∧
          expected A (copies (n := n) F) (fun k => v^k) = (v+(1-v)*score A F)^n) ∧
        (∀ m, pass A H m ≤ Real.sqrt (12*m+1) * pass A (copies (n := n) F) m) := by
  obtain ⟨F,hF,hp,h₁,hu⟩ := best hv ha
  refine ⟨F,hF,hp,h₁,hu,fun n => ⟨separate hF n,fun G hG =>
    ⟨fun v ht => ?_, all_quotas hv ha hG hF hp hu⟩⟩⟩
  exact ⟨(moment hv ha hG hu ht).trans_eq (power_eq ha hF n v).symm,
    power_eq ha hF n v⟩

#print axioms universal
#print axioms best
#print axioms all_quotas
end QuantumLearning.ProcessReading
