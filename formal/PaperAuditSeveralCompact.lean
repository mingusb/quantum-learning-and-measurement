import PaperAuditSeveralDimension

/-!
# Compact set of all linear responses below the directional information bound
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ}

def shell (F : Params p → ℝ) : Set (Params p →L[ℝ] ℝ) :=
  {g | ∀ v, g v ^ 2 ≤ 8.982 * F v}

def assemble (x : Params p) : Params p →L[ℝ] ℝ :=
  ∑ i, x i • (ContinuousLinearMap.proj i : Params p →L[ℝ] ℝ)

lemma reconstruct (g : Params p →L[ℝ] ℝ) : assemble (fun i => g (axis i)) = g := by
  ext v
  change (ContinuousLinearMap.apply ℝ ℝ v) (assemble _) = _
  rw [assemble,map_sum]
  simp only [map_smul,ContinuousLinearMap.apply_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
  simpa only [mul_comm] using decompose v g

theorem compact (F : Params p → ℝ) : IsCompact (shell F) := by
  let r := fun i => √(8.982 * F (axis i))
  have h : Continuous (assemble (p := p)) := by
    unfold assemble
    fun_prop
  have hc : IsClosed (shell F) := by
    unfold shell
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    exact isClosed_le (by fun_prop) continuous_const
  apply (isCompact_Icc (a := -r) (b := r) |>.image h).of_isClosed_subset hc
  intro g hg
  refine ⟨_,?_,reconstruct g⟩
  have hn (i : Fin p) : |g (axis i)| ≤ r i := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact hg _
  exact ⟨fun i => (abs_le.mp (hn i)).1, fun i => (abs_le.mp (hn i)).2⟩

#print axioms reconstruct
#print axioms compact
end QuantumLearning.Several.Fisher
