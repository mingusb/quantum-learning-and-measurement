import ReceiverSkyFringe

/-!
# An adverse pair for every linear phase even after multiple turns
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

theorem adverse_fraction (x : ℝ) {q : ℝ} (hq : 0 ≤ q) (ho : q ≤ 1) :
    ∃ (k : ℤ) (f : ℝ), |f| ≤ q/2 ∧
      |x - 2*f*x - k*π| ≤ (1-q)*(π/2) := by
  by_cases h : |x| ≤ π/2
  · refine ⟨0,q/2,by rw [abs_of_nonneg (by positivity)],?_⟩
    push_cast
    rw [show x-2*(q/2)*x-0*π = (1-q)*x by ring,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr ho)]
    exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ho)
  have hx := lt_of_not_ge h
  have hn : x ≠ 0 := abs_pos.mp (lt_trans (by positivity) hx)
  obtain ⟨k,hk⟩ := nearest_turn x
  let r := x-k*π
  have hq' : |q/2| = q/2 := abs_of_nonneg (by positivity)
  refine ⟨k,q/2*(r/x),?_,?_⟩
  · rw [abs_mul,hq',abs_div]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (abs_pos.mpr hn)).mpr
      (hk.trans hx.le))
  · rw [show x - 2*(q/2*(r/x))*x - k*π = (1-q)*r by unfold r;field_simp;ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr ho)]
    exact mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr ho)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- These are the only members required for both upper bounds. -/
def spansErrors (A B : Set E) (a b : E) (q : ℝ) :=
  ∀ f : ℝ, |f| ≤ q/2 → a + f • (b-a) ∈ A ∧ b - f • (b-a) ∈ B

theorem periodic_ceiling {A B : Set E} {a b : E} {q p : ℝ} (hq : 0 ≤ q) (ho : q ≤ 1)
    (he : spansErrors A B a b q) (N : Submodule ℝ E)
    (L : Phase E) (M : Readout Bool) (hp : familyGuarantee A B N (coherent L M) p) :
    p ≤ (1+Real.sin ((1-q)*(π/2)))/2 := by
  obtain ⟨k,f,hf,hk⟩ := adverse_fraction (L.eval (b-a)) hq ho
  obtain ⟨hl,hr⟩ := he f hf
  have h := hp _ hl _ hr 0 N.zero_mem
  rw [add_zero,add_zero,coherent_law,coherent_law] at h
  refine h.trans (phase_test_bound M _ _ ?_ k ?_)
  · nlinarith [Real.pi_pos]
  · rw [map_sub,map_add,map_smul,smul_eq_mul]
    rw [map_sub] at hk ⊢
    convert hk using 3
    ring
end

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.adverse_fraction
#print axioms QuantumLearning.Receiver.Decision.Sky.periodic_ceiling
