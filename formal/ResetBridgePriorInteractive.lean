import ResetBridgePriorEvents
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
variable {W : Type} [MeasurableSpace W]

open Real
variable {p : Source B (T × A) → Set W → ℝ}

theorem interaction (h : Interactive (pre.start A) r n p) (hb : 2 ≤ Fintype.card B)
    (hr : 1 ≤ r) (he : 0 < ε) (he' : 48 * gain * ε < 1) (hγ : 0 < γ)
    {Y : W → Mat (B × T × A)} (hm : Measurable Y)
    (hs : ∀ X, 1/2 + γ ≤ (h.simulate.law X).real {y | pre.dist X.val (Y y) / 2 ≤ ε}) :
    let D : ℝ := Fintype.card (B × T × A)
    max (D^2) (D^3 / √r) / (12 * factor γ * ε^2) ≤ n := by
  refine combine hr (Nat.cast_nonneg n) he hγ
    (arbitrary h.simulate hb he he' hγ (tester pre B A) Y ?_ hm ?_)
  · intro X Z y
    refine ((tester pre B A).triangle X Z (Y y)).trans ?_
    exact add_le_add ((tester_le pre X Z).trans (half_le_self (norm_nonneg _))) le_rfl
  · intro X
    exact (hs X).trans_eq (h.simulate.law_real X (measurableSet_le
      (((pre.dist_continuous X.val).div_const 2).measurable.comp hm) measurable_const))

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.interaction
