import GatePairGeometry
import GatePairAngle

/-!
# A minimizing input and an unused ancilla sector

Enlarge the ancilla of an attaining purification by a second copy.
The first state and the relative-unitary image are orthogonal to the
spare sector. A phase change of the returned vector makes their inner
product the nonnegative minimum modulus.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {n : Type} [Fintype n] [DecidableEq n]

theorem complete_frame {γ : Angle} {L R : Mat n} (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1)
    {x w : Ket n} (hx : ⟪x,x⟫_ℂ = 1) (hw : ⟪w,w⟫_ℂ = 1)
    (hk : ‖⟪act L x,act R x⟫_ℂ‖ = γ.k) (h0 : ⟪x,w⟫_ℂ = 0)
    (h1 : ⟪act L x,act R w⟫_ℂ = 0) :
    ∃ y : Ket n, Frame γ x y w ∧ ∀ z : Ket n, ‖⟪act L x,act R z⟫_ℂ‖ = ‖⟪y,z⟫_ℂ‖ := by
  let u := act (Rᴴ * L) x
  have hu : act R u = act L x := by
    unfold u
    rw [← act_mul, ← Matrix.mul_assoc, mul_eq_one_comm.mp hr, Matrix.one_mul]
  have he (z : Ket n) : ⟪u,z⟫_ℂ = ⟪act L x,act R z⟫_ℂ := by
    rw [← act_isometric (U := R) hr u z,hu]
  have huu : ⟪u,u⟫_ℂ = 1 := by rw [he,hu,act_isometric (U := L) hl,hx]
  have hx' : ‖⟪x,u⟫_ℂ‖ = γ.k := by rw [← inner_conj_symm,Complex.norm_conj,he,hk]
  obtain ⟨c,hc,hec⟩ := Phase.align ⟪x,u⟫_ℂ
  have hn : ‖c‖ = 1 := by
    have h := congrArg norm hc
    rw [norm_mul, Complex.norm_conj, norm_one] at h
    nlinarith [norm_nonneg c]
  refine ⟨c • u,⟨hx,?_,hw,?_,h0,?_⟩,?_⟩
  · rw [inner_smul_right, inner_smul_left, huu, mul_one, hc]
  · rw [inner_smul_right,hec,hx']
  · rw [inner_smul_left,he,h1,mul_zero]
  · intro z
    rw [inner_smul_left,norm_mul,Complex.norm_conj,hn,one_mul,he]

abbrev Work (n : Type) := n × (n ⊕ n)

def extended (A : Mat n) : Mat (Work n) := A ⊗ₖ (1 : Mat (n ⊕ n))

theorem extended_iso {A : Mat n} (h : Aᴴ * A = 1) : (extended A)ᴴ * extended A = 1 := by
  rw [extended,conjTranspose_kronecker,conjTranspose_one, ← mul_kronecker_mul,h,
    Matrix.one_mul,one_kronecker_one]

omit [DecidableEq n] in
theorem pure_inner {q : Type} [Fintype q] (B C : Matrix n q ℂ) (L R : Mat n) :
    ⟪pureKet B L,pureKet C R⟫_ℂ = (C * Bᴴ * Lᴴ * R).trace := by
  rw [pureKet, pureKet, pureVec_inner, conjTranspose_mul, ← Matrix.mul_assoc,
    trace_mul_cycle, ← Matrix.mul_assoc]

theorem Gate.frame [Nonempty n] (U : Gate n) :
    ∃ x y w : Ket (Work n), Frame U.angle x y w ∧
      ∀ z, ‖⟪act (extended U.minus) x,act (extended U.plus) z⟫_ℂ‖ = ‖⟪y,z⟫_ℂ‖ := by
  obtain ⟨B,hb,he⟩ := U.purify
  let D := fromCols B (0 : Mat n)
  let C := fromCols (0 : Mat n) B
  have hd : D * Dᴴ = B * Bᴴ := by
    simp [D,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows]
  have hc : C * Cᴴ = B * Bᴴ := by
    simp [C,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows]
  have hcd : C * Dᴴ = 0 := by
    simp [C,D,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows]
  have ht : (B * Bᴴ).trace = 1 := by
    rw [trace_mul_comm,← pureVec_inner,self,hb,one_pow,Complex.ofReal_one]
  refine ⟨pureVec D,?_⟩
  obtain ⟨y,hy,hy'⟩ := complete_frame (γ := U.angle) (x := pureVec D) (w := pureVec C)
    (extended_iso U.left) (extended_iso U.right)
    (by rw [pureVec_inner, trace_mul_comm,hd,ht])
    (by rw [pureVec_inner, trace_mul_comm,hc,ht])
    (by rw [extended,extended,← pureKet_act,← pureKet_act,pureKet_inner, hd,← pureKet_inner,he])
    (by rw [pureVec_inner, trace_mul_comm,hcd,trace_zero])
    (by rw [extended,extended,← pureKet_act,← pureKet_act,pure_inner,hcd,
      Matrix.zero_mul,Matrix.zero_mul,trace_zero])
  exact ⟨y,pureVec C,hy,hy'⟩

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.complete_frame
#print axioms QuantumLearning.GatePair.extended_iso
#print axioms QuantumLearning.GatePair.Gate.frame
