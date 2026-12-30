import PaperAuditMExponentLimit

/-!
# Optimizing over a family of tests

The family can depend on the list size and allowance. No compactness or
maximizing test is required. Even the tests witnessing the separate lower
bounds may differ from one another.
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.PaperAudit.Quota

theorem supremum_bounds {n m : ℕ} {e : ℝ} {S : Set ℝ}
    (hL : ∀ j ≤ n, j ≤ m → ∃ x ∈ S, mass n e j ≤ x)
    (hU : ∀ x ∈ S, ∀ v ∈ Set.Ioc (0:ℝ) 1, v^m * x ≤ (1-e+e*v)^n) :
    (∀ j ≤ n, j ≤ m → mass n e j ≤ sSup S) ∧
    (∀ v ∈ Set.Ioc (0:ℝ) 1, v^m * sSup S ≤ (1-e+e*v)^n) := by
  obtain ⟨x,hx,_⟩ := hL 0 (Nat.zero_le _) (Nat.zero_le _)
  have hs : S.Nonempty := ⟨x,hx⟩
  have hb : BddAbove S := by
    refine ⟨1,fun y hy => ?_⟩
    simpa only [one_pow,one_mul,mul_one,sub_add_cancel] using
      hU y hy 1 ⟨zero_lt_one,le_rfl⟩
  constructor
  · intro j hj hm
    obtain ⟨y,hy,h⟩ := hL j hj hm
    exact h.trans (le_csSup hb hy)
  · intro v hv
    have hp := pow_pos hv.1 m
    rw [mul_comm,←le_div_iff₀ hp]
    exact csSup_le hs fun y hy => (le_div_iff₀ hp).mpr
      ((mul_comm y _).trans_le (hU y hy v hv))

theorem supremum_exponent {e q : ℝ} {S : ℕ → Set ℝ}
    (he : e ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ico (0:ℝ) e)
    (hL : ∀ n : ℕ, ∀ j ≤ n, j ≤ ⌊(n:ℝ)*q⌋₊ → ∃ x ∈ S n, mass n e j ≤ x)
    (hU : ∀ n : ℕ, ∀ x ∈ S n, ∀ v ∈ Set.Ioc (0:ℝ) 1,
      v^⌊(n:ℝ)*q⌋₊ * x ≤ (1-e+e*v)^n) :
    Tendsto (fun n => -Real.log (sSup (S n)) / n) atTop (𝓝 (binaryDivergence q e)) :=
  floor_exponent (P := fun n => sSup (S n)) he hq
    (fun n => (supremum_bounds (hL n) (hU n)).1)
    (fun n => (supremum_bounds (hL n) (hU n)).2)

#print axioms supremum_bounds
#print axioms supremum_exponent

end QuantumLearning.PaperAudit.Quota
