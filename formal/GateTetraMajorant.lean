import GateTetraSeparation

/-!
# A common positive majorant for the four two-call Choi matrices
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def pure (x : Vector) : Mat Space := vecMulVec x (star x)

lemma pure_pos (x : Vector) : (pure x).PosSemidef :=
  posSemidef_vecMulVec_self_star _

def loss (g : Label) (t : ℝ) : Mat Space :=
  ((t⁻¹:ℝ):ℂ) • pure (both g - (t:ℂ) • unit)

def residue (g : Label) : Mat Space :=
  pure (first g + second g - (↑(2*a:ℝ):ℂ) • unit)

def slack : ℝ := wrong⁻¹ - right⁻¹

lemma slack_positive : 0 < slack :=
  sub_pos.mpr (by simpa only [one_div] using one_div_lt_one_div_of_lt weights.1 weights.2)

lemma loss_pos (g : Label) {t : ℝ} (ht : 0 < t) : (loss g t).PosSemidef :=
  (pure_pos _).smul (by positivity)

lemma exchange (g : Label) :
    loss g wrong + ((↑(right-wrong : ℝ)):ℂ) • pure unit =
    loss g right + (slack:ℂ) • pure (both g) := by
  have ht : (wrong:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr weights.1.ne'
  have hr : (right:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weights.1.trans weights.2).ne'
  ext i j
  simp only [loss,pure,slack,vecMulVec,of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Pi.sub_apply,Pi.smul_apply,Pi.star_apply,star_sub,star_mul,Complex.star_def,
    Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_inv]
  field_simp
  ring

def book : Mat Space :=
  ((↑(right-wrong : ℝ)):ℂ) • pure unit + (∑ g, loss g wrong) + ∑ g, residue g

lemma book_dominates (g : Label) : (slack:ℂ) • pure (both g) ≤ book := by
  have h₁ : loss g wrong ≤ ∑ j, loss j wrong :=
    Finset.single_le_sum (f:=fun j => loss j wrong)
      (fun j _ => (loss_pos j weights.1).nonneg) (Finset.mem_univ g)
  have h₂ : 0 ≤ ∑ j, residue j :=
    Finset.sum_nonneg (fun j _ => (pure_pos _).nonneg)
  unfold book
  apply le_trans _ (le_add_of_nonneg_right h₂)
  rw [add_comm]
  apply le_trans _ (add_le_add_left h₁ _)
  rw [exchange]
  exact le_add_of_nonneg_left (loss_pos _ (weights.1.trans weights.2)).nonneg

lemma book_pos : book.PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  exact le_trans ((pure_pos _).smul (show (0:ℂ) ≤ (slack:ℂ) by exact_mod_cast slack_positive.le)).nonneg
    (book_dominates 0)

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.pure_pos
#print axioms QuantumLearning.GateTetra.slack_positive
#print axioms QuantumLearning.GateTetra.loss_pos
#print axioms QuantumLearning.GateTetra.exchange
#print axioms QuantumLearning.GateTetra.book_dominates
#print axioms QuantumLearning.GateTetra.book_pos

