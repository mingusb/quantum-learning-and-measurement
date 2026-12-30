import ResetBridgePortBasis
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

open Testing.State

omit [Nonempty n] [DecidableEq n] in
lemma process_scale (X : Mat n) :
    process X = (Fintype.card n:ℂ) • X := by
  rw [process]

lemma scale_atom (i : n) :
    (((Fintype.card n:ℝ)⁻¹ • atom i i) * process (atom i i)).trace = 1 := by
  rw [process_scale,Matrix.smul_mul,Matrix.mul_smul,atom_mul,trace_smul,trace_smul,atom_trace,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul,mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

omit [Nonempty n] in
lemma scale_other {i j : n} (h : i ≠ j) :
    (((Fintype.card n:ℝ)⁻¹ • atom i i) * process (atom j j)).trace = 0 := by
  rw [process_scale,Matrix.smul_mul,Matrix.mul_smul,atom_zero _ _ _ _ h,smul_zero,smul_zero,trace_zero]

theorem state_flag (h : 1 < Fintype.card n) : ∃ A B, Flag (Fit.states n) A B := by
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp h
  let r := (Fintype.card n:ℝ)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  refine ⟨_,_,process_valid (atom_psd i) (atom_trace i),
    process_valid (atom_psd j) (atom_trace j),⟨_,_,(atom_psd i).smul hr,
      uniform_tester (proper n),?_,scale_atom i,scale_other hij⟩⟩
  rw [Matrix.le_iff,← smul_sub]
  exact (atom_complement i).smul hr

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.state_flag
