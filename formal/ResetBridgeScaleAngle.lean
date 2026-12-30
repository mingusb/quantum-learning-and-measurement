import ResetBridgeFeasible

/-!
# Small-angle limits on arbitrary filters of feasible points
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


open Filter Topology
namespace Candidate

variable {α : Type*} {F : Filter α} {f : α → Candidate}


def shrinks (F : Filter α) (f : α → Candidate) :=
  Tendsto (fun i => (f i).γ.θ) F (𝓝 0)

variable (h : shrinks F f)
include h

lemma cosine : Tendsto (fun i => (f i).γ.k) F (𝓝 1) := by
  simpa only [Angle.k,Real.cos_zero,Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp
    (show Tendsto _ _ _ from h)

lemma double_cosine : Tendsto (fun i => (f i).γ.ks 2) F (𝓝 1) := by
  have hh : Continuous (fun x : ℝ => capped (2*x)) := by unfold capped;fun_prop
  have ht : Tendsto (fun i => (f i).γ.θ) F (𝓝 0) := h
  have he := hh.continuousAt.tendsto.comp ht
  simpa only [Angle.ks,Nat.cast_ofNat,Function.comp_def,mul_zero,
    show capped 0 = 1 by rw [capped,min_eq_right Real.pi_div_two_pos.le,Real.cos_zero]]
    using he

lemma small_deficit : Tendsto (fun i => deficit (f i).γ) F (𝓝 0) := by
  simpa only [deficit,sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub (cosine h)

lemma sine_ratio : Tendsto (fun i => (f i).γ.s/(f i).γ.θ) F (𝓝 1) := by
  have ht : Tendsto (fun i => (f i).γ.θ) F (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun i => (f i).positive⟩
  have he := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right.comp ht
  simpa only [Angle.s,Function.comp_def,zero_add,Real.sin_zero,sub_zero,Real.cos_zero,
    smul_eq_mul,div_eq_mul_inv,mul_comm] using he

lemma quadratic_deficit :
    Tendsto (fun i => deficit (f i).γ/(f i).γ.θ^2) F (𝓝 (1/2)) := by
  have he := ((sine_ratio h).pow 2).div ((tendsto_const_nhds (x := (1:ℝ))).add
    (cosine h)) (by norm_num)
  rw [show (1:ℝ)^2/(1+1)=1/2 by norm_num] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  have hp := (f i).positive
  have hc := (f i).γ.hk
  simp only [Pi.div_apply,deficit]
  field_simp
  linarith only [(f i).γ.unit]

lemma double_sine :
    Tendsto (fun i => (1 - ((f i).γ.ks 2)^2)/(f i).γ.θ^2) F (𝓝 4) := by
  have he := (((tendsto_const_nhds (x := (2:ℝ))).mul (sine_ratio h)).mul (cosine h)).pow 2
  rw [show ((2:ℝ)*1*1)^2 = 4 by norm_num] at he
  refine he.congr' ?_
  have ht : Tendsto (fun i => (f i).γ.θ) F (𝓝 0) := h
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < Real.pi/4 by
    linarith [Real.pi_pos]))] with i hi
  rw [Angle.ks,capped,Nat.cast_ofNat,min_eq_right (by linarith),← Real.sin_sq,
    Real.sin_two_mul]
  unfold Angle.k Angle.s
  ring

end Candidate
end Three
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Three.Candidate.quadratic_deficit
#print axioms QuantumLearning.GatePair.Three.Candidate.double_sine
