import PaperAuditLabelBound

/-!
# Standardized scores and the unit-variance form of the phase bound
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Independent

open Matrix _root_.Phase _root_.Phase.Stream
open _root_.Phase.Metrology (effects_psd)
open QuantumLearning.Reset.Labels
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

open Finset
open QuantumLearning.GuardedPhase (cube signal)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {C d r : ι → ℝ}

def standard (C r : ι → ℝ) (i : ι) := √(C i) * r i

omit [Fintype ι] [DecidableEq ι] in
theorem standard_sq (hC : ∀ i, 0 < C i) (i : ι) :
    standard C r i ^ 2 = C i * r i ^ 2 := by
  rw [standard,mul_pow,Real.sq_sqrt (hC i).le]

theorem unit_residual (hC : ∀ i, 0 < C i)
    (h : ∀ i, r i ^ 2 + GuardedPhase.cost C r ≤ 1) (i : ι) :
    standard C r i ^ 2 / C i ≤ (1 / (1 + C i)) *
        (1 - ∑ j ∈ univ.erase i, standard C r j ^ 2) ∧
    standard C r i ^ 2 / C i ≤ 1 - ∑ j, standard C r j ^ 2 := by
  have hr := h i
  simp only [standard_sq hC, mul_div_cancel_left₀ _ (hC i).ne']
  constructor
  · rw [GuardedPhase.cost,← add_sum_erase _ _ (mem_univ i)] at hr
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (add_pos zero_lt_one (hC i))]
    linarith only [hr]
  · exact le_sub_iff_add_le.mpr hr

omit [DecidableEq ι] in
theorem unit_vector (hd : ∀ i, 0 ≤ d i) (hC : ∀ i, 0 < C i)
    (h : ∀ i, r i ^ 2 + GuardedPhase.cost C r ≤ 1) :
    let R := 1 - ∑ j, standard C r j ^ 2
    let b := fun i => |standard C r i| / √(C i * R)
    0 < R ∧ b ∈ cube ι ∧ R = 1 / (1 + GuardedPhase.cost C b) ∧
      |signal d r| ≤ √R * signal d b := by
  intro R b
  have hR : R = 1 - GuardedPhase.cost C r := by simp only [R, standard_sq hC, GuardedPhase.cost]
  have hs (i : ι) : r i ^ 2 ≤ R := by rw [hR]; exact le_sub_iff_add_le.mpr (h i)
  have hp : 0 < R := by
    by_contra! hn
    have hz (i : ι) : r i = 0 := sq_eq_zero_iff.mp (le_antisymm ((hs i).trans hn) (sq_nonneg _))
    simp [hR,GuardedPhase.cost,hz] at hn
    exact one_pos.not_ge hn
  have eq (i : ι) : b i = |r i| / √R := by
    have H := Real.sqrt_pos.mpr (hC i)
    dsimp only [b, standard]
    rw [abs_mul,abs_of_pos H,Real.sqrt_mul (hC i).le,mul_div_mul_left _ _ H.ne']
  have scale (i : ι) : √R * b i = |r i| := by
    rw [eq,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']
  refine ⟨hp,?_,?_,?_⟩
  · intro i
    rw [eq]
    refine ⟨div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _),
      (div_le_one (Real.sqrt_pos.mpr hp)).mpr ?_⟩
    exact le_of_sq_le_sq (by rw [sq_abs,Real.sq_sqrt hp.le]; exact hs i) (Real.sqrt_nonneg _)
  · have hcost : R * GuardedPhase.cost C b = GuardedPhase.cost C r := by
      rw [GuardedPhase.cost,GuardedPhase.cost,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← Real.sq_sqrt hp.le, ← mul_pow, scale, sq_abs]
    rw [eq_div_iff (add_pos_of_pos_of_nonneg zero_lt_one
      (GuardedPhase.cost_nonneg hC b)).ne',mul_add,mul_one,hcost,hR,sub_add_cancel]
  · rw [signal,signal,mul_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
    rw [mul_left_comm,scale,abs_mul,abs_of_nonneg (hd i)]

end QuantumLearning.PaperAudit.Independent

#print axioms QuantumLearning.PaperAudit.Independent.standard_sq
#print axioms QuantumLearning.PaperAudit.Independent.unit_residual
#print axioms QuantumLearning.PaperAudit.Independent.unit_vector
