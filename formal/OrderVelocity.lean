import OrderSaturate
import OrderStateLDL

/-!
# The two inequalities certified by a single rational velocity
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

open Metrology
open Complex

def phaseState := toC corr
def phaseDerivative := I • toC tangent

structure Velocity (F V L G : QMatrix) : Prop where
  positive : (toC F).PosDef
  transported : V * corr = L
  derivative : L-Lᵀ = tangent
  balanced : (F*V)ᵀ = -(F*V)
  cost : (4 : ℚ) • (L * Vᵀ) = G

variable {F V L G : QMatrix} {Ω : Type} [Fintype Ω]

theorem balance (w : Velocity F V L G) :
    (toC F * (I • toC V)).IsHermitian := by
  rw [Matrix.mul_smul, ← toC_mul, Matrix.IsHermitian, conjTranspose_smul,
      ← toC_adj, w.balanced, toC_neg, Complex.star_def, Complex.conj_I,
      neg_smul, smul_neg, neg_neg]

theorem differentiated (w : Velocity F V L G) :
    phaseDerivative = (I • toC V)*phaseState + phaseState*(I • toC V)ᴴ := by
  have h := state_pd.isHermitian.eq
  have hs : toC corr * (toC V)ᴴ = (toC L)ᴴ := by
    rw [← w.transported,toC_mul,conjTranspose_mul,h]
  rw [phaseDerivative, phaseState, ← w.derivative, toC_sub, toC_adj, smul_sub,
    conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hs, ← toC_mul,
    w.transported, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]

theorem velocity_cost (w : Velocity F V L G) :
    toC G = (4 : ℝ) • ((I • toC V)*phaseState*(I • toC V)ᴴ) := by
  rw [phaseState, ← w.cost,toC_four,toC_mul,toC_adj,
    Matrix.smul_mul, ← toC_mul, w.transported, conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_I,
    mul_neg, I_mul_I, neg_neg, one_smul]
  ext i j
  simp

theorem lower_design (w : Velocity F V L G) :
    ∃ H : Fin 8 → CM, (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = toC F ∧
      oneFisher H phaseState phaseDerivative = rp (toC F) (toC G) := by
  rw [velocity_cost w, rp_smul]
  exact attainable state_pd w.positive (balance w) (differentiated w)

theorem upper_design (w : Velocity F V L G) (H : Ω → CM)
    (hH : ∀ i, (H i).PosSemidef) :
    oneFisher H phaseState phaseDerivative ≤ rp (∑ i, H i) (toC G) := by
  let K := I • toC V
  obtain ⟨S,_,hs,_,_⟩ := invertible_factor state_pd
  have hx : phaseState = Sᴴ * Sᴴᴴ := by rw [phaseState,conjTranspose_conjTranspose,hs]
  have hh : phaseDerivative = K*Sᴴ*Sᴴᴴ + Sᴴ*(K*Sᴴ)ᴴ := by
    rw [differentiated w,hx,conjTranspose_mul]
    simp only [K, Matrix.mul_assoc]
  have hg : K*phaseState*Kᴴ = K*Sᴴ*(K*Sᴴ)ᴴ := by
    rw [hx,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [velocity_cost w,rp_smul, hg]
  exact oneFisher_le hx hh hH

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.balance
#print axioms Phase.ThreeCalls.differentiated
#print axioms Phase.ThreeCalls.velocity_cost
#print axioms Phase.ThreeCalls.lower_design
#print axioms Phase.ThreeCalls.upper_design

