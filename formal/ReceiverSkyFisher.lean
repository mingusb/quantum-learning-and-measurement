import ReceiverSkyClassical
import ReceiverSkyReduction

/-!
# Fisher information and the ambiguity of any finite observed string
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

lemma both_positive {x : ℝ} (hx : |x| ≤ 1/10^32) (i : Bool) : 0 < prob balanced x i := by
  have he : |Real.sin (2*x)| < 1 := by
    apply lt_of_le_of_lt Real.abs_sin_le_abs
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  cases i
  · rw [(balanced_mass x).2]; linarith [(abs_lt.mp he).2]
  rw [(balanced_mass x).1]; linarith [(abs_lt.mp he).1]

theorem full_support (φ : ℝ) (i : Bool × Bool) : 0 < observed φ i := by
  rcases i with ⟨i,j⟩
  cases i
  · exact mul_pos (by norm_num [fraction] : 0 < 1-fraction) (both_positive (axis_small φ).2 j)
  exact mul_pos (by norm_num [fraction] : 0 < fraction) (both_positive (axis_small φ).1 j)

theorem ordinary_fisher (φ : ℝ) : fisher observed φ = phaseInfo φ := by
  refine tendsto_nhds_unique (ordinary (p:=observed) ?_ (full_support φ)) (record_rate φ)
  rintro ⟨i,j⟩
  cases i <;> cases j <;> simp only [observed,tagged,ite_true,ite_false,Bool.false_eq_true,
    (balanced_mass _).1,(balanced_mass _).2,first,second] <;> fun_prop

theorem finite_support {n : ℕ} (φ : ℝ) (v : Fin n → Bool × Bool) :
    0 < ∏ j, observed φ (v j) := Finset.prod_pos (fun _ _ => full_support _ _)

theorem finite_ambiguity {n : ℕ} (φ : ℝ) (v : Fin n → Bool × Bool) :
    (0 < ∏ j, observed φ (v j)) ∧ (0 < ∏ j, observed (φ+π) (v j)) ∧
    record (φ+π) ≠ record φ :=
  ⟨finite_support _ _,finite_support _ _,signed_distinct _⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.both_positive
#print axioms QuantumLearning.Receiver.Decision.Sky.full_support
#print axioms QuantumLearning.Receiver.Decision.Sky.ordinary_fisher
#print axioms QuantumLearning.Receiver.Decision.Sky.finite_support
#print axioms QuantumLearning.Receiver.Decision.Sky.finite_ambiguity
