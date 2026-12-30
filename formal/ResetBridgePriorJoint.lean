import ResetBridgePriorLikelihood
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

def scoreMoment (s : Split D d) (q : Coordinates d κ) (h : ℝ)
    (p : Mat d → Ω → ℝ) (t : Ω → κ → ℝ) (x : κ → ℝ) :=
  ∑ i, ∑ y, moment s q h (likelihood q p y) i (t y i) x

variable [Nonempty D]

theorem score_integrable (hs : s.DoublesTrace) (hh : 0 < h)
    (hp : Regular q p L) (t : Ω → κ → ℝ) :
    IntegrableOn (scoreMoment s q h p t) (box κ h) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun y _ =>
    moment_integrable hs q hh (likelihood_smooth hp y) i (t y i)

theorem joint_identity (hs : s.DoublesTrace) (hh : 0 < h)
    (hr : 2 * radius (Fintype.card D) h ≤ 1/2)
    (hp : Regular q p L) (t : Ω → κ → ℝ) :
    (∫ x in box κ h, scoreMoment s q h p t x) = Fintype.card κ * Z s q h := by
  have hi (i : κ) (y : Ω) :=
    moment_integrable hs q hh (likelihood_smooth hp y) i (t y i)
  have hg (y : Ω) : IntegrableOn (fun x => amp s q h x^2 * likelihood q p y x) (box κ h) :=
    (((amp_cont s q h).pow 2).mul (likelihood_smooth hp y).continuous).continuousOn.integrableOn_Icc
  have he (i : κ) :
      (∫ x in box κ h, ∑ y, moment s q h (likelihood q p y) i (t y i) x) = Z s q h := by
    rw [integral_finsetSum _ (fun y _ => hi i y)]
    simp_rw [fun y => integration_by_parts hs q hh (likelihood_smooth hp y) i (t y i)]
    rw [← integral_finsetSum _ (fun y _ => hg y)]
    simp only [joint_total hs hh hr hp,Z]
  unfold scoreMoment
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun y _ => hi i y))]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.score_integrable
#print axioms QuantumLearning.Reset.CosinePrior.joint_identity
