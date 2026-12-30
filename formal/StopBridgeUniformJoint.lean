import StopBridgeUniformTester
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

namespace Uniform
variable [Nonempty D]

theorem joint (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (n : ℕ) :
    JointTester (tester D n) := by
  constructor
  · intro y
    cases y
    · apply Matrix.le_iff.mp
      exact QuantumLearning.WordFamily.tensor_mono
        (n:=fun _ : Fin n => D × D) (X:=fun _ => effect D)
        (Y:=fun _ => carry D (probe D)) (fun _ => effect_pos) (fun _ => majorant)
    exact copies_psd n effect_pos
  intro C hC
  simp only [Fintype.sum_bool,tester,ite_true,Bool.false_eq_true,ite_false,add_sub_cancel]
  change (Stream.tensor (n:=fun _ : Fin n => D × D) (fun _ => carry D (probe D)) *
    Stream.tensor (n:=fun _ : Fin n => D × D) C).trace = 1
  rw [Stream.tensor_mul,Stream.tensor_trace]
  refine prod_eq_one fun i _ => ?_
  rw [trace_carry_mul,(hC i).2,Matrix.mul_one,trace_one]

omit [DecidableEq D] [Nonempty D] in
theorem overlap (V : Mat D) :
    rp (effect D) (choiOp V) = ‖star (vector D) ⬝ᵥ choiKet V‖^2 := by
  rw [rp,effect,choiOp,trace_outer,vecMulVec_mulVec,dotProduct_smul,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,
    star_dotProduct (choiKet V),Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.ofReal_re]

omit [Nonempty D] in
theorem acceptance (V : Mat D) (n : ℕ) :
    law (tester D n) V true = (‖star (vector D) ⬝ᵥ choiKet V‖ ^ n)^2 := by
  change rp (copies n (effect D)) (copies n (choiOp V)) = _
  rw [rp_repeat (Y:=choiOp V) n effect_pos (posSemidef_vecMulVec_self_star _),overlap,pow_right_comm]

#print axioms joint
#print axioms acceptance
end Uniform
end Phase.Certification.Integrated
