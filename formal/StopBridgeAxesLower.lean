import StopBridgeTwoAxes
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

namespace Quadratures
variable {n m : ℕ}

variable {ρ : Mat (Modes n)} {V : Matrix (Axes n) (Axes n) ℝ}
  {L : Matrix (Axes n) (Option (Axes n)) ℂ}

theorem lower (hn : 0 < n) (hm : 0 < m) (hf : Feasible m (A n) 1 V ρ L) :
    ∃ i, optimum n m ≤ V i i := by
  obtain ⟨B,z,hb,hz,hl⟩ := hf.pure_vectors
  have hd (a) : ‖z a‖^2 = V a a := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),hz]
    rfl
  obtain ⟨j,hj⟩ := rare B (pureVec_unit hb hf.rho_trace) hn
  have ha (a) : (⟪z a,pureKet B (A n (some a))⟫_ℂ).re = 1 / (2*m:ℝ) := by
    rw [hl,eq_div_iff (by positivity : (2:ℝ)*m ≠ 0),mul_comm,hf.gain,Matrix.one_apply_eq]
  have hx := ha (first j)
  have hy := ha (second j)
  rw [first_state] at hx
  rw [second_state] at hy
  have h := joint_bound (z (first j)) (z (second j)) (pureKet B (rise j))
    (pureKet B (fall j)) (by rw [hz,Complex.ofReal_im])
  rw [hx,hy,show 1/(2*m:ℝ)+1/(2*m:ℝ)=1/(m:ℝ) by field_simp; norm_num] at h
  have hu := aggregate hm hj (add_nonneg (sq_nonneg _) (sq_nonneg _)) h
  rw [hd,hd] at hu
  rcases le_max_iff.mp hu with hu|hu
  · exact ⟨_,hu⟩
  · exact ⟨_,hu⟩

theorem lower_joint (hn : 0 < n) (hm : 0 < m) {μ : Axes n → ℝ}
    (hp : JointReports m (U n) μ 1 V) : ∃ i, optimum n m ≤ V i i := by
  obtain ⟨_,_,hf⟩ := (jointReports_iff_feasible hm (sensor n)).mp hp
  exact lower hn hm hf

#print axioms lower
#print axioms lower_joint
end Quadratures
end Phase.UnitaryMemory
