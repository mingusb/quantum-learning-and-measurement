import StopBridgeQuadratureInput
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

namespace Quadratures
variable {n m : ℕ}


theorem mode_feasible (r s v : ℝ) (hn : r^2+(n:ℝ)*s^2 = 1)
    (ht : 2*m*v*(r+s) = (1:ℝ)) :
    ∃ ρ L, Feasible m (A n) 1 ((2*v^2) • (1 : Matrix (Axes n) (Axes n) ℝ)) ρ L := by
  refine ⟨probe n r s * (probe n r s)ᴴ,?_⟩
  apply pure_feasible (A n) (probe n r s) (fun a => (v:ℂ) • mode a)
  · rw [trace_probe,hn,Complex.ofReal_one]
  · intro a b
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,mode_gram,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split <;> simp
    ring
  · intro a
    rw [inner_smul_left,mode_nominal,mul_zero]
  · intro a b
    rw [inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,sub_zero,overlap,Matrix.one_apply]
    split
    · linarith only [ht]
    · simp

def scale (n : ℕ) := (Real.sqrt (n*((n:ℝ)+1)))⁻¹

theorem scale_identity (hn : 0 < n) :
    (n:ℝ) * (n+1) * scale n ^ 2 = 1 := by
  rw [scale,inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]

theorem upper (hn : 0 < n) (hm : 0 < m) :
    ∃ ρ L, Feasible m (A n) 1 (optimum n m • (1 : Matrix (Axes n) (Axes n) ℝ)) ρ L := by
  have hh := scale_identity hn
  let r := (n:ℝ) * scale n
  let s := scale n
  let v := r/(2*m)
  have h₁ : r^2+n*s^2 = 1 := by
    unfold r s
    linarith only [hh]
  have h₂ : 2*m*v*(r+s) = 1 := by
    unfold v
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*m ≠ 0)]
    unfold r s
    linarith only [hh]
  have hv : optimum n m = 2*v^2 := by
    unfold optimum v r
    field_simp
    linarith only [hh]
  rw [hv]
  exact mode_feasible _ _ _ h₁ h₂

theorem joint_optimum (hn : 0 < n) (hm : 0 < m) (μ : Axes n → ℝ) :
    IsLeast {t : ℝ | ∃ V, JointReports m (U n) μ 1 V ∧ ∀ i, V i i ≤ t} (optimum n m) := by
  constructor
  · refine ⟨_,(jointReports_iff_feasible hm (sensor n)).mpr (upper hn hm),?_⟩
    intro i
    simp
  · rintro t ⟨V,hv,ht⟩
    obtain ⟨i,hi⟩ := lower_joint hn hm hv
    exact hi.trans (ht i)

#print axioms mode_feasible
#print axioms upper
#print axioms joint_optimum
end Quadratures
end Phase.UnitaryMemory
