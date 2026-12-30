import ResetBridgePriorYoung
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

def loss (u x : κ → ℝ) := ∑ i, (u i - x i)^2

def risk (q : Coordinates d κ) (p : Mat d → Ω → ℝ) (t : Ω → κ → ℝ) (x : κ → ℝ) :=
  ∑ y, likelihood q p y x * loss (t y) x

def bayes (s : Split D d) (q : Coordinates d κ) (h : ℝ)
    (p : Mat d → Ω → ℝ) (t : Ω → κ → ℝ) :=
  ∫ x in box κ h, density s q h x * risk q p t x

omit [DecidableEq κ] in
theorem loss_cont (w : κ → ℝ) : Continuous (loss w) := by
  unfold loss
  fun_prop

theorem risk_cont (hp : Regular q p L) (t : Ω → κ → ℝ) :
    Continuous (risk q p t) :=
  continuous_finsetSum _ fun y _ => (likelihood_smooth hp y).continuous.mul (loss_cont _)

theorem weighted_integrable (s : Split D d) (h : ℝ) (hp : Regular q p L) (t : Ω → κ → ℝ) :
    IntegrableOn (fun x => amp s q h x ^ 2 * risk q p t x) (box κ h) :=
  (((amp_cont _ _ _).pow 2).mul (risk_cont hp t)).continuousOn.integrableOn_Icc

theorem bayes_eq (s : Split D d) (q : Coordinates d κ) (h : ℝ)
    (p : Mat d → Ω → ℝ) (t : Ω → κ → ℝ) :
    bayes s q h p t = (∫ x in box κ h, amp s q h x ^ 2 * risk q p t x) / Z s q h := by
  unfold bayes density
  simp only [div_mul_eq_mul_div, integral_div]

theorem young_at_point (hp : Regular q p L) (he : AtPoint q p (coord q x) e)
    (s : Split D d) (h : ℝ) (t : Ω → κ → ℝ) (c : ℝ) :
    2*c * scoreMoment s q h p t x ≤
      amp s q h x ^ 2 * risk q p t x + c^2 * (4 * energy s q h x + amp s q h x ^ 2 * e.info) := by
  simp only [scoreMoment,moment,risk,joint_factor hp he]
  simp only [likelihood,← he.base]
  exact young e (grad s q h x) (amp s q h x) c (fun y i => t y i - x i)

theorem young_at [Nonempty D] (hs : s.DoublesTrace) (hh : 0 < h)
    (hr : 2 * radius (Fintype.card D) h ≤ 1/2) (hp : Regular q p L)
    (t : Ω → κ → ℝ) (x : κ → ℝ) (c : ℝ) :
    2*c * scoreMoment s q h p t x ≤
      amp s q h x ^ 2 * risk q p t x + c^2 * (4 * energy s q h x + amp s q h x ^ 2 * L) := by
  by_cases hx : amp s q h x = 0
  · have ht : 0 ≤ energy s q h x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [scoreMoment,moment,scoreMass,hx,zero_pow (by decide : 2 ≠ 0),zero_mul,
      mul_zero,add_zero,Finset.sum_const_zero,zero_add]
    positivity
  obtain ⟨e,he,hb⟩ := hp.local_info _ (support hs hh hr hx)
  refine (young_at_point hp he s h t c).trans ?_
  gcongr

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.bayes_eq
#print axioms QuantumLearning.Reset.CosinePrior.young_at
