import DustFocusStrict

/-!
# For an isotropic reference motion the first variation cancels
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

variable {T t : ℝ} {S : Mat} {K L : ℝ → Mat} (p : Path T S K)

def Isotropic := ∀ u ∈ Icc 0 T, ∃ b : ℝ, p.J u = b • (1:Mat)

theorem scalar_inverse {M : Mat} {b : ℝ} (h : M = b • (1:Mat)) :
    ∃ c : ℝ, M⁻¹ = c • (1:Mat) := by
  have ha : M.adjugate = b • (1:Mat) := by
    rw [h,Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.inv_def,ha,smul_smul]
  exact ⟨_,rfl⟩

theorem scalar_test (hi : Isotropic p) (h : t ∈ Icc 0 T)
    {B : Mat} (hb : trace B = 0) : trace (H p t * B) = 0 := by
  rw [test_integral p h]
  obtain ⟨a,ha⟩ := hi t h
  have hz : ∀ s ∈ uIcc t T, trace (p.J t * axes p s * (p.J t)ᵀ * B) = 0 := by
    intro s hs
    rw [uIcc_of_le h.2] at hs
    obtain ⟨_,hc⟩ := hi s (Icc_subset_Icc_left h.1 hs)
    obtain ⟨b,hb'⟩ := scalar_inverse hc
    rw [ha,axes,hb']
    simp only [transpose_smul,transpose_one,smul_mul_assoc,one_mul,trace_smul,hb,smul_zero]
  exact (intervalIntegral.integral_congr (g := fun _ => (0:ℝ))
    (fun s hs => hz s hs)).trans (by simp)

theorem smaller {L : ℝ → Mat} (q : Path T S L) (ht : 0 < T) (hi : Isotropic p)
    (hn : ∃ s ∈ Icc 0 T, L s ≠ K s)
    (hz : ∀ s ∈ Icc 0 T, trace (L s-K s) = 0) :
    (q.J T).det < (p.J T).det := by
  have a := cost_positive p q ht hn
  have b := log_difference p q ht.le
  have h : (∫ s in (0:ℝ)..T, tested p (fun u => L u-K u) s) = 0 := by
    apply (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    intro s hs
    rw [uIcc_of_le ht.le] at hs
    exact scalar_test p hi hs (hz s hs)
  rw [h,sub_zero] at b
  have hT := right_mem_Icc.mpr ht.le
  exact (Real.log_lt_log_iff (q.regular _ hT) (p.regular _ hT)).mp
    (sub_pos.mp (b.symm ▸ a))

end QuantumLearning.Receiver.Grain.Focus

#print axioms QuantumLearning.Receiver.Grain.Focus.scalar_inverse
#print axioms QuantumLearning.Receiver.Grain.Focus.scalar_test
#print axioms QuantumLearning.Receiver.Grain.Focus.smaller

