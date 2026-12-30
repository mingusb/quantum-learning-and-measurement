import ResetBridgePriorExactEnergy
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

variable {f : (κ → ℝ) → ℝ}

def jointDensity (s : Split D d) (q : Coordinates d κ) (h : ℝ)
    (f : (κ → ℝ) → ℝ) (x : κ → ℝ) := density s q h x * f x

theorem joint_deriv (hc : DifferentiableAt ℝ (cut s q h) x)
    (hf : DifferentiableAt ℝ f x) (i : κ) :
    part (jointDensity s q h f) x i = scoreMass s q h f i x / Z s q h := by
  have hd : DifferentiableAt ℝ (amp s q h) x := (root_smooth h x).mul hc
  have hu : DifferentiableAt ℝ (jointDensity s q h f) x := by
    unfold jointDensity density
    simp only [div_eq_mul_inv]
    exact ((hd.pow 2).mul_const _).mul hf
  have hj := ((((has_part hd i).fun_pow 2).div_const (Z s q h)).fun_mul (has_part hf i))
  have he := (has_part hu i).unique hj
  rw [he,amp_part hc]
  simp only [axis,Function.update_eq_self,scoreMass]
  ring

theorem log_deriv {f : (κ → ℝ) → ℝ} (hf : DifferentiableAt ℝ f x) (hf' : f x ≠ 0)
    (i : κ) : f x * part (fun z => Real.log (f z)) x i = part f x i := by
  have hu := (hf.hasFDerivAt.log hf').fderiv
  rw [part,hu]
  change f x * ((f x)⁻¹ * part f x i) = _
  rw [← mul_assoc,mul_inv_cancel₀ hf',one_mul]

variable [Nonempty D]
theorem score_identity (hs : s.DoublesTrace) (hh : 0 < h)
    (hr : 2 * radius (Fintype.card D) h ≤ 1/2) (hp : Regular q p L)
    (hc : DifferentiableAt ℝ (cut s q h) x) (i : κ) (y : Ω) :
    let f := likelihood q p y
    let G := jointDensity s q h f
    G x * part (fun z => Real.log (G z)) x i = scoreMass s q h f i x / Z s q h := by
  intro f G
  have hf : DifferentiableAt ℝ f x :=
    (likelihood_smooth hp y).differentiable one_ne_zero _
  by_cases hz : amp s q h x = 0
  · simp [G,jointDensity,scoreMass,density,hz]
  obtain ⟨e,he,_⟩ := hp.local_info _ (support hs hh hr hz)
  by_cases hy : e.p y = 0
  · have he' : f x = 0 := by rw [show f x = _ from (congrFun he.base y).symm,hy]
    have hg : G x = 0 := by unfold G; rw [jointDensity,he',mul_zero]
    rw [hg,zero_mul]
    unfold f
    rw [joint_factor hp he,hy,mul_zero,zero_mul,zero_div]
  have hd : DifferentiableAt ℝ (amp s q h) x := (root_smooth h x).mul hc
  have hu : DifferentiableAt ℝ G x := by
    unfold G jointDensity density
    simp only [div_eq_mul_inv]
    exact ((hd.pow 2).mul_const _).mul hf
  have hg : G x ≠ 0 := by
    have hey : f x ≠ 0 := by unfold f; rw [likelihood,← he.base]; exact hy
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ hz) (Z_pos hs q hh).ne') hey
  exact (log_deriv hu hg i).trans (joint_deriv hc hf i)

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.joint_deriv
#print axioms QuantumLearning.Reset.CosinePrior.log_deriv
#print axioms QuantumLearning.Reset.CosinePrior.score_identity
