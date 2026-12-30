import ResetBridgeTilt

/-!
# Exponential contrast bound uniform over all branches of a tree
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

open Envelope
variable {m : Menu} {next : Fin m.L → Tree}


namespace Envelope.Parameters

open _root_.QuantumLearning.GatePair.Tree
variable (P : Parameters) {n : ℝ} {t : Tree}


def factorAt (n : ℝ) (t : Tree) :=
  Real.exp (-(P.C/2*P.cost t)/(1-P.largest n))

lemma factor_range (ha : P.largest n < 1) (t : Tree) :
    P.factorAt n t ∈ Set.Icc (0:ℝ) 1 := by
  have h := P.cpos
  have ht := P.cost_nonneg t
  exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr ha.le))⟩

lemma factor_step (ha : P.largest n < 1) (next : Fin m.L → Tree) (i : Fin m.L)
    (hi : m.allowed i) : P.factorAt n (node m next) *
      Real.exp (P.charge m i/(1-P.largest n)) ≤ P.factorAt n (next i) := by
  rw [factorAt,factorAt,← Real.exp_add,← add_div,Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr ha.le)
  have h := P.cost_step next hi
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left h P.cpos]

lemma factor_sum (ha : P.largest n < 1) (next : Fin m.L → Tree)
    (hw : (node m next).energy ≤ P.W) (hb : (node m next).budget ≤ n) (p : m.Path) :
    P.factorAt n (node m next) ≤ ∑ i, (p.stop i).c * P.factorAt n (next i) := by
  have h := p.tilt ha (P.charge_le next hw hb) (P.charged next hw p)
  refine le_trans (le_mul_of_one_le_right (P.factor_range ha (node m next)).1 h) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  by_cases hi : m.allowed i
  · exact mul_le_mul_of_nonneg_left (P.factor_step ha next i hi) (p.stop i).hc
  · rw [p.forbidden i hi]
    change (0:ℝ) * _ ≤ 0 * _
    simp

theorem exponential_score (ha : P.largest n < 1) (t : Tree) (hw : t.energy ≤ P.W)
    (hb : t.budget ≤ n) (a d : Bool) (G : Gram) :
    t.value a d G ≤ G.score (P.factorAt n t) := by
  induction t generalizing G with
  | done => simp [terminal,factorAt,cost,Tree.energy,budget]
  | node m next ih =>
    exact bound_node (P.factor_range ha _) (fun i => P.factor_range ha (next i))
      (P.factor_sum ha next hw hb) (fun i hi =>
        ih i ((energy_child next hi).trans hw) ((budget_child next hi).trans hb)) G

theorem exponential (ha : P.largest n < 1) (t : Tree) (hw : t.energy ≤ P.W)
    (hb : t.budget ≤ n) (a d : Bool) :
    t.value a d prior ≤ Real.sqrt (1 - Real.exp (-(P.C*P.cost t)/(1-P.largest n))) := by
  refine (P.exponential_score ha t hw hb a d prior).trans_eq ?_
  have he : prior.score (P.factorAt n t) = Real.sqrt (1-(P.factorAt n t)^2) := by
    change Real.sqrt (((1/2)*1+(1/2)*1)^2 - (2*P.factorAt n t*((1/2)*1))^2) = _
    ring_nf
  rw [he,factorAt,pow_two,← Real.exp_add,← add_div]
  congr 4
  ring

end Envelope.Parameters
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Envelope.Parameters.exponential_score
#print axioms QuantumLearning.GatePair.Envelope.Parameters.exponential
