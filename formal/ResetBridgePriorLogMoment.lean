import ResetBridgePriorLog
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

def logMoment (s : Split D d) (q : Coordinates d κ) (h : ℝ)
    (p : Mat d → Ω → ℝ) (t : Ω → κ → ℝ) (x : κ → ℝ) :=
  ∑ y, jointDensity s q h (likelihood q p y) x *
    ∑ i, (t y i - x i) * part (fun u => Real.log (jointDensity s q h (likelihood q p y) u)) x i

variable [Nonempty D]
theorem logMoment_ae (hs : s.DoublesTrace) (hh : 0 < h)
    (hr : 2 * radius (Fintype.card D) h ≤ 1/2) (hp : Regular q p L)
    (t : Ω → κ → ℝ) :
    logMoment s q h p t =ᵐ[volume.restrict (box κ h)]
      (fun x => scoreMoment s q h p t x / Z s q h) := by
  filter_upwards [ae_restrict_of_ae (ae_cut s q h)] with x hx
  unfold logMoment scoreMoment
  simp only [Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm,score_identity hs hh hr hp hx i y,moment,mul_div_assoc]

theorem logMoment_exact (hs : s.DoublesTrace) (hh : 0 < h)
    (hr : 2 * radius (Fintype.card D) h ≤ 1/2) (hp : Regular q p L)
    (t : Ω → κ → ℝ) :
    IntegrableOn (logMoment s q h p t) (box κ h) ∧
    (∫ x in box κ h, logMoment s q h p t x) = Fintype.card κ := by
  have hm := logMoment_ae hs hh hr hp t
  refine ⟨((score_integrable hs hh hp t).div_const _).congr hm.symm,?_⟩
  rw [integral_congr_ae hm,integral_div,joint_identity hs hh hr hp,
    mul_div_cancel_right₀ _ (Z_pos hs q hh).ne']

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.logMoment_exact
