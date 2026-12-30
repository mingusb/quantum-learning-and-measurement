import ReceiverSkyLeafIdentity

/-!
# A separate upper bound for each measurement history at four phases
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

def corner : ℂ := ⟨splitFactor,splitFactor⟩

theorem corner_unit : ‖corner‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  change splitFactor*splitFactor+splitFactor*splitFactor=(1:ℝ)^2
  rw [← sq,split_sq];norm_num

theorem corner_identity (u v w : ℂ) :
    folded (likelihood u v w) corner = splitFactor*tripleMark u v w := by
  simp only [folded,likelihood,fringeTerm,corner,tripleMark,Complex.mul_re,
    Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im]
  linear_combination 2*splitFactor*(u.re*v.re*w.re+u.re*v.im*w.im+
    u.im*v.re*w.im+u.im*v.im*w.re)*split_sq

theorem leaf_majorant {u v w : ℂ} (h : ‖u‖=1) (j : ‖v‖=1) (k : ‖w‖=1) :
    Real.sqrt 14 * |folded (likelihood u v w) corner| ≤ charged (likelihood u v w) := by
  have hm (r : ℝ) (hr : r^2=7) : r*tripleMark u v w ≤ charged (likelihood u v w) := by
    have ht := certificate_complex (u+v+w) (pairSum u v w) (u*v*w) r hr
    rw [leaf_cross h j k,leaf_weight h j k] at ht
    linarith only [ht]
  have hs : (Real.sqrt 14 * splitFactor)^2=7 := by
    rw [mul_pow,split_sq,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [corner_identity]
  rcases le_total 0 (splitFactor*tripleMark u v w) with h|h
  · rw [abs_of_nonneg h,← mul_assoc]; exact hm _ hs
  · rw [abs_of_nonpos h,mul_neg,← mul_assoc,← neg_mul]
    exact hm _ (by rw [neg_sq,hs])

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.corner_unit
#print axioms QuantumLearning.Receiver.Decision.Sky.corner_identity
#print axioms QuantumLearning.Receiver.Decision.Sky.leaf_majorant
