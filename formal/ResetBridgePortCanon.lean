import ResetBridgePortTurn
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

structure Canon (V : Submodule ℝ (Mat n)) (H : Mat n) : Prop where
  positive : H.PosSemidef
  total : H.trace = 1
  kill : ∀ D ∈ V, (D*H).trace = 0

omit [Nonempty n] in
lemma Canon.test (h : Canon V H) : tester V H := by
  refine ⟨h.positive,fun X hx => ?_⟩
  have ht := h.kill _ hx.2
  rwa [Matrix.sub_mul,Matrix.one_mul,trace_sub,h.total,sub_eq_zero] at ht

lemma canon_uniform (hv : ∀ D ∈ V, D.trace = 0) :
    Canon V ((Fintype.card n:ℝ)⁻¹ • (1 : Mat n)) := by
  refine ⟨PosSemidef.one.smul (by positivity),?_,fun D hd => ?_⟩
  · rw [trace_smul,trace_one,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · rw [Matrix.mul_smul,Matrix.mul_one,trace_smul,hv D hd,smul_zero]

def dilute (O : Type) [Fintype O] [DecidableEq O] (X : Mat n) :=
  (Fintype.card O:ℝ)⁻¹ • carry O X

omit [Nonempty n] [Fintype n] [DecidableEq n] in
lemma fold_dilute (h : Fintype.card O ≠ 0) (X : Mat n) :
    traceOut (dilute O X) = X := by
  rw [dilute,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_natCast,traceOut_smul,foldCarry,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr h)]

omit [Nonempty n] in
lemma dilute_psd (O : Type) [Fintype O] [DecidableEq O] (hx : X.PosSemidef) :
    (dilute O X).PosSemidef := (liftPSD hx).smul (by positivity)

omit [Nonempty n] [Fintype n] [DecidableEq n] in
lemma dilute_scale (O : Type) [Fintype O] [DecidableEq O] (r : ℝ) (X : Mat n) :
    dilute O (r • X) = (r/(Fintype.card O:ℝ)) • carry O X := by
  rw [dilute,← Complex.coe_smul r,carry_smul,Complex.coe_smul,
    smul_smul,div_eq_mul_inv,mul_comm]

omit [Nonempty n] [DecidableEq n] in
lemma dilute_trace (h : Fintype.card O ≠ 0) (X Y : Mat n) :
    (carry O X * dilute O Y).trace = (X*Y).trace := by
  rw [trace_carry_mul,fold_dilute h]

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.Canon.test
#print axioms QuantumLearning.Reset.Reuse.Compete.canon_uniform
#print axioms QuantumLearning.Reset.Reuse.Compete.fold_dilute
#print axioms QuantumLearning.Reset.Reuse.Compete.dilute_trace
