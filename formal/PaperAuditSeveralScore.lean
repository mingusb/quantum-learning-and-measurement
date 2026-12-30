import PaperAuditJointCovariance

/-!
# The score vector is a joint estimate with Fisher covariance
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports


variable {p : ℕ} {Ω : Type} [Fintype Ω]
abbrev Params (p : ℕ) := Fin p → ℝ

def axis (i : Fin p) : Params p := Pi.single i (1:ℝ)

lemma decompose (v : Params p) (f : Params p →L[ℝ] ℝ) :
    ∑ i, v i * f (axis i) = f v := by
  have he : ∑ i, v i • axis i = v := by
    ext j
    simp [Finset.sum_apply,axis,Pi.single_apply,mul_ite]
  have hh := congrArg f he
  simpa only [map_sum,map_smul,smul_eq_mul] using hh

variable (R : StopBridge.Reference (Params p) Ω)
def matrix : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => R.form (axis i) (axis j)

def components (i : Fin p) := R.score (axis i)

lemma row (i : Fin p) (v : Params p) :
    coordinate (matrix R) i v = R.form (axis i) v := by
  simp only [coordinate_apply,mulVec,dotProduct,matrix,Matrix.of_apply,StopBridge.Reference.form,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← decompose v (R.D y),Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma direction (u v : Params p) :
    u ⬝ᵥ matrix R *ᵥ v = R.form u v := by
  change ∑ i, u i * coordinate (matrix R) i v = _
  simp only [row,StopBridge.Reference.form,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← decompose u (R.D y),Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem score_joint :
    Reset.Precision.Joint R.Q (components R) 0 (matrix R) (matrix R) := by
  constructor
  · intro i
    exact R.centered (axis i)
  · intro i v
    have hh := (R.law.smooth v).mean_deriv (components R i)
    rw [row]
    exact hh.congr_deriv (R.directional _ _)
  intro i j
  simp only [components,Pi.zero_apply,sub_zero,matrix,Matrix.of_apply,
    StopBridge.Reference.form,StopBridge.Reference.score]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : R.Q y 0 = 0
  · simp [hy]
  field_simp

#print axioms decompose
#print axioms row
#print axioms direction
#print axioms score_joint
end QuantumLearning.Several.Fisher
