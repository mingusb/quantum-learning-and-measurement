import ResetBridgeNoiseJoint
import GuardedPhaseFinite
import ResetBridgeLabelProjection

/-!
# Independent scores at unequal channels
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Independent

open Matrix _root_.Phase _root_.Phase.Stream
open _root_.Phase.Metrology (effects_psd)
open QuantumLearning.Reset.Labels
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

variable {ι n Λ Ω : Type} [Fintype ι] [Fintype Λ] [DecidableEq n]
  {V : Submodule ℝ (Mat n)} (s : ι → Source Λ V)

def law (z : ι → Λ) := ∏ j, (s j).p (z j)
def score (i : ι) (z : ι → Λ) := (s i).score (z i)

theorem nonnegative (z : ι → Λ) : 0 ≤ law s z :=
  Finset.prod_nonneg fun i _ => ((s i).positive (z i)).le

variable [DecidableEq ι]

theorem factor (f : ι → Λ → ℝ) :
    (∑ z : ι → Λ, law s z * ∏ j, f j (z j)) =
    ∏ j, ∑ a, (s j).p a * f j a := by
  simp only [law,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : ι => Λ) (fun i a => (s i).p a * f i a)).symm

theorem mass : ∑ z : ι → Λ, law s z = 1 := by
  simpa only [Finset.prod_const_one,mul_one,Source.mass] using factor s (fun _ _ => 1)

omit [DecidableEq n] in
theorem independent_expansion (w : ι → Λ → ℝ) (Z : ι → Λ → Mat n) :
    (∑ z : ι → Λ, (∏ j, w j (z j)) • tensor (fun j => Z j (z j))) =
      tensor (fun j => ∑ a, w j a • Z j a) := by
  ext x t
  simp only [Matrix.sum_apply,Matrix.smul_apply,tensor_apply,
    Complex.real_smul,Complex.ofReal_prod,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : ι => Λ)
    (fun i z => (w i z : ℂ) * Z i z (x i) (t i))).symm

omit [Fintype Λ] in
theorem selected_product (i : ι) (z : ι → Λ) (f : ι → Λ → ℝ) (g : Λ → ℝ) :
    (∏ j, f j (z j)) * g (z i) =
    ∏ j, (f j (z j) * if j = i then g (z j) else 1) := by
  rw [Finset.prod_mul_distrib]
  simp

end QuantumLearning.PaperAudit.Independent

#print axioms QuantumLearning.PaperAudit.Independent.nonnegative
#print axioms QuantumLearning.PaperAudit.Independent.factor
#print axioms QuantumLearning.PaperAudit.Independent.mass
#print axioms QuantumLearning.PaperAudit.Independent.independent_expansion
#print axioms QuantumLearning.PaperAudit.Independent.selected_product
