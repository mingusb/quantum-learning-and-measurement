import ResetBridgePriorRisk
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {p : Mat d → Measure W} {L M : ℝ} {t : W → κ → ℝ}

variable [Nonempty D]

theorem Measured.vanTrees [Nonempty κ] (hp : Measured q p L) (hL : 0 ≤ L)
    (hs : s.DoublesTrace) (hh : 0 < h) (hr : 2 * radius (Fintype.card D) h ≤ 1/2)
    (ht : Measurable t) (hb : ∀ y, t y ∈ box κ M) :
    (Fintype.card κ : ℝ)^2 / (41 * Fintype.card κ / h^2 + L) ≤ measuredBayes s q h p t := by
  have hu := weighted_on_box s q h (hp.continuous hs hh hr ht hb)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨Ω,_,a,v,ha,hv⟩ := hp.approx ht hb h he
  refine (van_trees hs hh hr ha hL v).trans ?_
  have hi := weighted_on_box s q h (risk_cont ha v).continuousOn
  have hd : IntegrableOn (fun x => density s q h x * ε) (box κ h) :=
    ((density_cont s q h).mul continuous_const).continuousOn.integrableOn_Icc
  have hy : ∫ x in box κ h, density s q h x * ε = ε := by
    rw [integral_mul_const,density_one hs q hh,one_mul]
  unfold bayes measuredBayes
  conv_rhs => rhs; rw [← hy]
  rw [← integral_add hu hd]
  refine setIntegral_mono_on hi (hu.add hd) measurableSet_Icc ?_
  intro x hx
  rw [← mul_add]
  by_cases hz : amp s q h x = 0
  · simp [density,hz]
  have hpos : 0 ≤ density s q h x := div_nonneg (sq_nonneg _) (Z_pos hs q hh).le
  apply mul_le_mul_of_nonneg_left _ hpos
  linarith only [(abs_le.mp (hv x hx (support hs hh hr hz)).2).1]

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.Measured.vanTrees
