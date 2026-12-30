import ResetBridgePriorInterior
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

omit [DecidableEq κ] in
theorem root_smooth (h : ℝ) : Differentiable ℝ (root (κ := κ) h) := by
  have hd (S : Finset κ) : Differentiable ℝ (fun x : κ → ℝ => ∏ i ∈ S, wave h (x i)) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiable_const _
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (((wave_smooth h).differentiable one_ne_zero).comp (differentiable_apply i)).mul ih
  exact hd _

theorem ae_cut (s : Split D d) (q : Coordinates d κ) (h : ℝ) :
    ∀ᵐ x, DifferentiableAt ℝ (cut s q h) x := by
  let r := radius (Fintype.card D) h
  have hd : LipschitzWith ‖r⁻¹‖₊ (fun t : ℝ => t/r) := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    rw [Real.dist_eq,Real.dist_eq,← sub_div,div_eq_mul_inv,abs_mul,coe_nnNorm,
      Real.norm_eq_abs,mul_comm]
  have hn := (perturb s q).lipschitzWith.norm
  have hc := (((LipschitzWith.const 2).sub (hd.comp hn)).min
    (LipschitzWith.const 1)).max (LipschitzWith.const 0)
  exact hc.ae_differentiableAt

theorem ae_amp (s : Split D d) (q : Coordinates d κ) (h : ℝ) :
    ∀ᵐ x, DifferentiableAt ℝ (amp s q h) x := by
  filter_upwards [ae_cut s q h] with x hx
  exact (root_smooth h x).mul hx

theorem has_part {f : (κ → ℝ) → ℝ} (hf : DifferentiableAt ℝ f x) (i : κ) :
    HasDerivAt (axis f x i) (part f x i) (x i) := by
  have hd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hf.hasFDerivAt
  exact hd.comp_hasDerivAt _ (update_deriv x i _)

theorem amp_part (hc : DifferentiableAt ℝ (cut s q h) x) (i : κ) :
    part (amp s q h) x i = grad s q h x i := by
  have hd := has_part (f := amp s q h) ((root_smooth h x).mul hc) i
  have hc' : HasDerivAt (axis (cut s q h) x i) (dc s q h x i) (x i) :=
    (has_part hc i).differentiableAt.hasDerivAt
  have he := (root_axis_deriv h x i (x i)).fun_mul hc'
  simp only [axis, Function.update_eq_self] at he
  exact hd.unique he

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.ae_cut
#print axioms QuantumLearning.Reset.CosinePrior.ae_amp
#print axioms QuantumLearning.Reset.CosinePrior.has_part
#print axioms QuantumLearning.Reset.CosinePrior.amp_part
