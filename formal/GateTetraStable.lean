import GateTetraBill

/-!
# The independent tester tolerates a nonzero probability of a fault
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open _root_.Phase.Metrology

variable {n : ℕ} {X : Label → Mat Space} {s t : ℝ}

lemma label_mass (h : channelFault X s) (k : Label) :
    (∑ j, rp (effect j) (X k)) = 1 := by
  obtain ⟨A,B,ha,hb,he⟩ := (h.2.2 k).1
  simp only [rp,← Complex.re_sum,← trace_sum,← Matrix.sum_mul,total,he,normalized_W ha hb]
  rfl

lemma perfect_correct (g : Label) : rp (effect g) (guess g) = 1 := by
  rw [rp,guess,gate_prob,classified]
  simp [P]

lemma label_correct (h : channelFault X s) (g : Label) : s ≤ rp (effect g) (X g) := by
  have hm := rp_nonneg (valid_effect g) (Matrix.le_iff.mp (h.2.2 g).2)
  rwa [rp_sub,rp_smul,perfect_correct,mul_one,sub_nonneg] at hm

lemma effect_average (h : channelFault X s) (ht : 1 ≤ t) :
    (∑ j, rp (effect j) (weightedCalls X t j)) / 4 ≤ 1 + (t-1)*(1-s) := by
  have he : (∑ j, rp (effect j) (∑ k, X k)) = 4 := by
    have eq (j : Label) : rp (effect j) (∑ k, X k) = ∑ k, rp (effect j) (X k) := by
      simp only [rp,Matrix.mul_sum,trace_sum,Complex.re_sum]
    simp_rw [eq]
    rw [Finset.sum_comm]
    simp [label_mass h,Label]
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => label_correct h g)
  simp only [Finset.sum_const,Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at hb
  simp only [weighted_decompose,rp_add,rp_smul,Finset.sum_add_distrib,← Finset.mul_sum,he]
  linarith only [mul_le_mul_of_nonpos_left hb (sub_nonpos.mpr ht)]

theorem effect_moment (h : channelFault X s) (ht : 1 ≤ t) :
    expected X (built effect : Panel n) (fun d => t^d) ≤ (1 + (t-1)*(1-s))^n := by
  have h0 := zero_le_one.trans ht
  rw [repeat_weight valid_effect h h0]
  apply pow_le_pow_left₀ _ (effect_average h ht)
  exact div_nonneg (Finset.sum_nonneg fun i _ => rp_nonneg (valid_effect i)
    (weighted_psd h h0 i)) (by norm_num)

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.label_mass
#print axioms QuantumLearning.GateTetra.perfect_correct
#print axioms QuantumLearning.GateTetra.label_correct
#print axioms QuantumLearning.GateTetra.effect_average
#print axioms QuantumLearning.GateTetra.effect_moment

