import StopBridgePanel
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

variable {r p m h l : ℕ} {K : MatrixPath r p} {D : Matrix (Fin r) (Fin p) ℝ}
  {M : Matrix (Fin l) (Direction r) ℝ}

def labelSlope (M : Matrix (Fin l) (Direction r) ℝ)
    (D : Matrix (Fin r) (Fin p) ℝ) (j : ℕ) := Matrix.of fun w i =>
  2 * M w none * ∑ a, (j:ℝ) * M w (some a) * D a i

theorem Adapted.read_empty (hk : Adapted K D) (M : Matrix (Fin l) (Direction r) ℝ)
    (j : ℕ) (w : Fin l) : reading K M j 0 w = M w none ^ 2 := by
  rw [reading,((hk.vacuum j).fixed _).nominal,at_basis]
  simp [Complex.norm_real,Real.norm_eq_abs]

theorem Adapted.read_label (hk : Adapted K D) (M : Matrix (Fin l) (Direction r) ℝ)
    (j : ℕ) (w : Fin l) (i : Fin p) :
    HasDerivAt (fun t : ℝ => reading K M j (Pi.single i t) w) (labelSlope M D j w i) 0 := by
  have hd := ((hk.vacuum j).fixed M).outcome i w
  simpa only [reading,labelSlope,Matrix.of_apply,Matrix.mulVec_smul,Pi.smul_apply,at_basis,smul_eq_mul] using hd

theorem Adapted.labels (hk : Adapted K D) (hm : Mᵀ * M = 1) (m : ℕ) :
    Matches (fun w => M w none ^ 2) (labelSlope M D m) (repeatedLaw K M m) := by
  constructor
  · intro θ w
    exact sum_nonneg fun j _ => mul_nonneg
      (renewed_nonneg (survival_init K θ) (hk.survival_decreases θ) m j) (sq_nonneg _)
  · intro θ
    unfold repeatedLaw
    rw [sum_comm]
    simp only [← Finset.mul_sum,read_sum hm]
    exact renewed_sum (survival_init K θ) m
  · ext w
    simp [repeatedLaw,renewed_nominal hk.survival_nominal,hk.read_empty,ite_mul]
  intro i w
  have hd := HasDerivAt.fun_sum (u := range (m+1)) fun j _ =>
    (renewed_diff (z := fun t => survival K (Pi.single i t)) (hk.survival_diff i) m j).mul
      (hk.read_label M j w i)
  simpa only [repeatedLaw,Pi.mul_apply,Pi.single_zero,renewed_nominal hk.survival_nominal,
    zero_mul,zero_add,ite_mul,one_mul,Finset.sum_ite_eq',Finset.mem_range,Nat.lt_succ_self,
    ite_true] using hd

def ratioReport (M : Matrix (Fin l) (Direction r) ℝ) (R : Matrix (Fin h) (Fin l) ℝ)
    (a : Fin h) (w : Fin l) := R a w / M w none

variable {R : Matrix (Fin h) (Fin l) ℝ} {B : Matrix (Fin h) (Fin r) ℝ}

theorem label_response (hn : ∀ w, M w none ≠ 0) (hr : R * M = expanded B)
    (D : Matrix (Fin r) (Fin p) ℝ) (m : ℕ) (a : Fin h) (i : Fin p) :
    ∑ w, labelSlope M D m w i * ratioReport M R a w =
      (B * (((2:ℝ)*m) • D)) a i := by
  have hh (j : Fin r) : ∑ w, R a w * M w (some j) = B a j :=
    Matrix.ext_iff.mpr hr a (some j)
  rw [Matrix.mul_apply]
  simp only [labelSlope,Matrix.of_apply,ratioReport,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← hh j,Finset.sum_mul]
  refine sum_congr rfl fun w _ => ?_
  have hh' := hn w
  field_simp

#print axioms Adapted.labels
#print axioms label_response
end Phase.UnitaryMemory
