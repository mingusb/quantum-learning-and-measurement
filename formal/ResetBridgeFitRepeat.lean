import ResetBridgeFitTrial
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

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : E} {a : Ω → E} {p : Eval n E}


def repeatSum (p : Eval n E) : ℕ → Eval n E
  | 0 => ret 0
  | k+1 => bind (repeatSum p k) (fun x => mapped p (fun y => x+y))

def average (p : Eval n E) (k : ℕ) : Eval n E :=
  mapped (repeatSum p k) (fun x => (k:ℝ)⁻¹ • x)

omit [Nonempty n] [InnerProductSpace ℝ E] in
theorem Lab.repeatSum (hp : Lab V R N p) (k : ℕ) :
    Lab V R (k*N) (Fit.repeatSum p k) := by
  induction k with
  | zero =>
    rw [zero_mul,Fit.repeatSum]
    exact Lab.pure _
  | succ k ih =>
    rw [Nat.succ_mul,Fit.repeatSum]
    exact Lab.chain ih (fun _ => hp.map _)

omit [Nonempty n] in
theorem Lab.average (hp : Lab V R N p) (k : ℕ) :
    Lab V R (k*N) (Fit.average p k) := (hp.repeatSum k).map _

lemma add_risk {L : (E → ℝ) → ℝ} (hL : Expectation L) (hm : Centered L μ) (x a : E) :
    L (fun y => risk (a+μ) (x+y)) = risk a x + L (risk μ) := by
  have he (y : E) : risk (a+μ) (x+y) =
      (risk a x + 2 * inner ℝ (x-a) (y-μ)) + risk μ y := by
    simp only [risk,add_sub_add_comm,norm_add_sq_real]
  simp only [he]
  rw [hL.add,hL.const_add,hL.smul,hm,mul_zero,add_zero]

omit [Nonempty n] in
theorem Lab.sum_risk (hp : Lab V R N p) (hx : proc V X) (hm : Centered (p X) μ) (k : ℕ) :
    Fit.repeatSum p k X (risk ((k:ℝ) • μ)) = k * p X (risk μ) := by
  induction k with
  | zero => simp [Fit.repeatSum,ret,risk]
  | succ k ih =>
    rw [Fit.repeatSum,bind,Nat.cast_succ,add_smul,one_smul]
    simp only [mapped, add_risk (hp.expectation hx) hm]
    rw [((hp.repeatSum k).expectation hx).add_const,ih,add_mul,one_mul]

omit [Nonempty n] in
theorem Lab.avg_risk (hp : Lab V R N p) (hx : proc V X) (hm : Centered (p X) μ) (hk : 0 < k) :
    Fit.average p k X (risk μ) = p X (risk μ) / k := by
  have hk' : 0 < (k:ℝ) := by positivity
  have h (y : E) :
      risk μ ((k:ℝ)⁻¹ • y) = ((k:ℝ)⁻¹)^2 * risk ((k:ℝ) • μ) y := by
    rw [risk,risk,← mul_pow,← Real.norm_of_nonneg (inv_nonneg.mpr hk'.le),← norm_smul,
      smul_sub,inv_smul_smul₀ hk'.ne',Real.norm_of_nonneg (inv_nonneg.mpr hk'.le)]
  simp only [Fit.average,mapped,h]
  rw [((hp.repeatSum k).expectation hx).smul,hp.sum_risk hx hm]
  field_simp

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.Lab.average
#print axioms QuantumLearning.Reset.Reuse.Fit.Lab.avg_risk
