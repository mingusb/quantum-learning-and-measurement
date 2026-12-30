import PaperAuditMemoryCuts

/-!
# No positive constant survives the loss of coherent input memory
-/

noncomputable section
namespace QuantumLearning.Reset.Precision.Clock

open Matrix _root_.Phase _root_.Phase.Metrology QuantumLearning.GuardedPhase
open _root_.Phase.UnitaryMemory QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

/-- Relative to a perfectly distinguishable phase pair and the exact
local information for the same gate, both fractions can be arbitrarily small. -/
theorem no_positive_fraction {ε : ℝ} (hε : 0 < ε) (budget : ℕ) :
    ∃ m : ℕ, budget < m ∧
      archiveValue channelSpace (singles m) (X 0) (X (Real.pi/m)) <
        ε * phaseGap m (X 0) (X (Real.pi/m)) branch ∧
      optimum channelSpace X (singles m) 1 < ε * jAll channelSpace m (X 0) (D 0) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (budget : ℝ) (2 / ε))
  obtain ⟨hb,he⟩ := max_lt_iff.mp hn
  have hb' : budget < n := by exact_mod_cast hb
  have hn₀ : 0 < n := Nat.zero_le _ |>.trans_lt hb'
  have hn₁ : n ≤ n^2 := by nlinarith
  have hm := hn₀.trans_le hn₁
  have h₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have h₁ := (div_lt_iff₀ hε).mp he
  refine ⟨n^2,hb'.trans_le hn₁,?_,?_⟩
  · obtain ⟨h,heq⟩ := contrast_cut _ hm
    rw [heq,mul_one]
    refine h.trans_lt ?_
    rw [Nat.cast_pow,Real.sqrt_sq h₀.le,div_lt_iff₀ (by positivity)]
    linarith only [Real.pi_lt_four,h₁]
  · rw [(information_cut _).1, (information_cut _).2, sq ((↑(n^2 : ℕ)) : ℝ), ← mul_assoc]
    apply lt_mul_of_one_lt_left (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hn₁) hε.le
    linarith only [h₁,h₂]

theorem million_resets :
    phaseGap 1000000 (X 0) (X (Real.pi/1000000)) branch = 1 ∧
    archiveValue channelSpace (singles 1000000) (X 0) (X (Real.pi/1000000)) <
      1571/1000000 ∧
    jAll channelSpace 1000000 (X 0) (D 0) = 1000000000000 ∧
    optimum channelSpace X (singles 1000000) 1 = 1000000 := by
  obtain ⟨hc,he⟩ := contrast_cut 1000000 (by decide)
  obtain ⟨hi,hj⟩ := information_cut 1000000
  norm_num only [Nat.cast_ofNat] at hc he hi hj
  refine ⟨he,hc.trans_lt ?_,hj,hi⟩
  linarith only [Real.pi_lt_d4]

#print axioms no_positive_fraction
#print axioms million_resets
end QuantumLearning.Reset.Precision.Clock
