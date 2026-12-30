import ResetBridgePortPulse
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

def turn (t : ℝ) := Complex.exp (t * Complex.I)

lemma turn_unit (t : ℝ) : turn t * conj (turn t) = 1 := by
  rw [turn,← Complex.exp_conj, map_mul, Complex.conj_ofReal,Complex.conj_I,
    mul_neg,Complex.exp_neg,mul_inv_cancel₀ (Complex.exp_ne_zero _)]

omit [Fintype n] [DecidableEq n] [Nonempty n] in
lemma turn_smul (t : ℝ) (X : Mat n) :
    turn t • X = (Real.cos t) • X + (Real.sin t) • (Complex.I • X) := by
  rw [turn,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,add_smul,
    mul_smul,Complex.coe_smul,Complex.coe_smul]

omit [Fintype n] [DecidableEq n] [Nonempty n] in
lemma turn_star (t : ℝ) (X : Mat n) :
    conj (turn t) • X = (Real.cos t) • X + (Real.sin t) • ((-Complex.I) • X) := by
  rw [turn,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,map_add,map_mul,
    Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,add_smul,mul_smul,
    Complex.coe_smul,Complex.coe_smul]

def send (i j : O) (B U : Mat n) (t : ℝ) :=
  (Fintype.card O : ℝ) • pulse i j B U (turn t)

omit [Fintype n] [Nonempty n] in
theorem send_coeff (i j : O) (B U : Mat n) (L : Mat (O × n) →ₗ[ℝ] ℝ) :
    ∃ a x y, ∀ t, L (send i j B U t) = wave a x y t := by
  let r : ℝ := Fintype.card O
  let K := chord i j U
  refine ⟨r * (L (atom i i ⊗ₖ (1-B)) + L (atom j j ⊗ₖ B)),
    r * (L K + L Kᴴ), r * (L ((-Complex.I) • K) + L (Complex.I • Kᴴ)), fun t => ?_⟩
  simp only [send,pulse,turn_star,turn_smul,map_add,map_smul,smul_eq_mul,wave,r,K]
  ring

omit [Fintype n] [Nonempty n] in
theorem send_fold (h : i ≠ j) (B U : Mat n) (t : ℝ) :
    traceOut (send i j B U t) = (Fintype.card O:ℂ) • (1:Mat n) := by
  rw [send,← Complex.coe_smul,Complex.ofReal_natCast,traceOut_smul,pulse_fold h]

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.turn_unit
#print axioms QuantumLearning.Reset.Reuse.Compete.send_coeff
#print axioms QuantumLearning.Reset.Reuse.Compete.send_fold
