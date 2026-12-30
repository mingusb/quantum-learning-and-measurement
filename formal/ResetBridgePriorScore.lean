import ResetBridgePriorAxis
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}


variable {f : (κ → ℝ) → ℝ}

omit [Fintype κ] in
theorem update_deriv (x : κ → ℝ) (i : κ) (t : ℝ) :
    HasDerivAt (Function.update x i) (Pi.single i 1) t := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self,Pi.single_eq_same]
    exact hasDerivAt_id' t
  · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    exact hasDerivAt_const t _

theorem axis_deriv (hf : ContDiff ℝ 1 f) (x : κ → ℝ) (i : κ) (t : ℝ) :
    HasDerivAt (axis f x i) (part f (Function.update x i t) i) t :=
  ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (update_deriv x i t)

theorem part_cont (hf : ContDiff ℝ 1 f) (i : κ) : Continuous (fun x => part f x i) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

def scoreMass (s : Split D d) (q : Coordinates d κ) (h : ℝ)
    (f : (κ → ℝ) → ℝ) (i : κ) (x : κ → ℝ) :=
  amp s q h x ^ 2 * part f x i + (2 * f x * amp s q h x) * grad s q h x i

def moment (s : Split D d) (q : Coordinates d κ) (h : ℝ)
    (f : (κ → ℝ) → ℝ) (i : κ) (a : ℝ) (x : κ → ℝ) :=
  (a - x i) * scoreMass s q h f i x

variable [Nonempty D]
theorem moment_integrable (hs : s.DoublesTrace) (q : Coordinates d κ) (hh : 0 < h)
    (hf : ContDiff ℝ 1 f) (i : κ) (a : ℝ) :
    IntegrableOn (moment s q h f i a) (box κ h) := by
  have he : Continuous (fun x : κ → ℝ => a - x i) :=
    continuous_const.sub (continuous_apply i)
  have hi : Continuous (fun x => (a - x i) * (amp s q h x ^ 2 * part f x i)) :=
    he.mul (((amp_cont s q h).pow 2).mul (part_cont hf i))
  have ht : Continuous (fun x => (a - x i) * (2 * f x * amp s q h x)) :=
    he.mul ((continuous_const.mul hf.continuous).mul (amp_cont _ _ _))
  unfold moment scoreMass
  simp only [mul_add, ← mul_assoc (a - _) _ (grad _ _ _ _ _)]
  exact Integrable.add hi.continuousOn.integrableOn_Icc (grad_mul_integrable hs hh q i ht)

theorem score_axis (hs : s.DoublesTrace) (q : Coordinates d κ) (hh : 0 < h)
    (hf : ContDiff ℝ 1 f) (i : κ) (x : κ → ℝ) :
    ∀ᵐ t, HasDerivAt (fun u => axis (amp s q h) x i u ^ 2 * axis f x i u)
      (scoreMass s q h f i (Function.update x i t)) t := by
  filter_upwards [amp_axis_deriv hs q hh x i] with t ht
  have he := (ht.fun_pow 2).fun_mul (axis_deriv hf x i t)
  convert he using 1
  simp only [scoreMass,axis]
  ring

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.moment_integrable
#print axioms QuantumLearning.Reset.CosinePrior.score_axis
