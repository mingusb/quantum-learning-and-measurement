import LearnBridgeFockTransit

/-!
# Scaling an arbitrary record density and restoring its weight
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)

open Wick During
open Wick.Readout (Budget)
open QuantumLearning.Control.Readout (Detector effect state)
open QuantumLearning.Control.Feedback (Instrument action_slide send_comp exitAt enter Stack small_comp)
variable {ι : Type} [Fintype ι] {M G s d : ℝ}
    (A : Budget ι G) (P : Spectrum ι M) (S : Program ι H)

open QuantumLearning.Control.Readout (state_effect state_one sqrt_effect)
variable (W : H →L[ℂ] F)

def divisor := 1 + ‖W‖

omit [CompleteSpace H] [CompleteSpace F] in
theorem divisor_pos : 0 < divisor W := by unfold divisor; positivity

def shrink := (divisor W : ℂ)⁻¹ • W

omit [CompleteSpace H] [CompleteSpace F] in
theorem shrink_small : ‖shrink W‖ ≤ 1 := by
  rw [shrink,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (divisor_pos W).le,
    inv_mul_le_iff₀ (divisor_pos W),mul_one]
  exact le_add_of_nonneg_left zero_le_one

omit [CompleteSpace H] [CompleteSpace F] in
theorem shrink_cancel (u : H) : (divisor W : ℂ) • shrink W u = W u := by
  rw [shrink,smul_apply,smul_smul,mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr (divisor_pos W).ne'),one_smul]

theorem complementary : 0 ≤ (1:Op H) - effect (shrink W) := by
  refine sub_nonneg.mpr ((ContinuousLinearMap.norm_map_le_norm_iff_le _).mp fun v => ?_)
  exact ((shrink W).le_of_opNorm_le (shrink_small W) v).trans_eq (one_mul _)

def rejected := CFC.sqrt ((1:Op H) - effect (shrink W))

theorem complementary_norm (v : H) :
    ‖shrink W v‖^2 + ‖rejected W v‖^2 = ‖v‖^2 := by
  rw [← state_effect,← state_effect,← map_add,rejected,sqrt_effect (complementary W),
    add_sub_cancel,state_one]

omit [CompleteSpace H] [CompleteSpace F] in
theorem restored (v : Joint E H) :
    ‖send W v‖^2 = divisor W ^ 2 * ‖send (shrink W) v‖^2 := by
  have h : send W v = (divisor W : ℂ) • send (shrink W) v := by
    have he : W = (divisor W : ℂ) • shrink W :=
      ContinuousLinearMap.ext fun x => (shrink_cancel W x).symm
    change sendL W v = (divisor W : ℂ) • sendL (shrink W) v
    conv_lhs => rw [he,map_smul]
    rfl
  rw [h,norm_smul,Complex.norm_real,Real.norm_of_nonneg (divisor_pos W).le,mul_pow]

#print axioms complementary_norm
#print axioms restored

end Boson
end QuantumLearning.Stationary
