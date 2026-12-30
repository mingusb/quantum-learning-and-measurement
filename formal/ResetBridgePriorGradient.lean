import ResetBridgePriorDensity
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.BoundedVariation
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}

open Real

def axis (f : (κ → ℝ) → ℝ) (x : κ → ℝ) (i : κ) (t : ℝ) :=
  f (Function.update x i t)

def dc (s : Split D d) (q : Coordinates d κ) (h : ℝ) (x : κ → ℝ) (i : κ) :=
  deriv (axis (cut s q h) x i) (x i)

def grad (s : Split D d) (q : Coordinates d κ) (h : ℝ) (x : κ → ℝ) (i : κ) :=
  partialWave h x i * cut s q h x + root h x * dc s q h x i

theorem partial_cont (h : ℝ) (i : κ) : Continuous (fun x : κ → ℝ => partialWave h x i) :=
  ((slope_cont _).comp (continuous_apply i)).mul
    (continuous_finsetProd _ (fun j _ => (wave_smooth h).continuous.comp (continuous_apply j)))

theorem axis_meas {f : (κ → ℝ) → ℝ} (hf : Continuous f) (i : κ) :
    Measurable (fun x => deriv (axis f x i) (x i)) := by
  have hu : Continuous (Function.uncurry fun x : κ → ℝ => axis f x i) :=
    hf.comp (continuous_update i)
  have ht : Measurable (fun x : κ → ℝ => (x, x i)) :=
    (continuous_id'.prodMk (continuous_apply i)).measurable
  exact (measurable_deriv_with_param hu).comp ht

theorem dc_meas (s : Split D d) (q : Coordinates d κ) (h : ℝ) (i : κ) :
    Measurable (fun x => dc s q h x i) :=
  axis_meas (cut_cont s q h) i

theorem grad_meas (s : Split D d) (q : Coordinates d κ) (h : ℝ) (i : κ) :
    Measurable (fun x => grad s q h x i) :=
  ((partial_cont h i).measurable.mul (cut_cont s q h).measurable).add
    ((root_cont _).measurable.mul (dc_meas _ _ _ _))

variable [Nonempty D]

theorem dc_bound (hs : s.DoublesTrace) (hh : 0 < h)
    (q : Coordinates d κ) (x : κ → ℝ) (i : κ) : ‖dc s q h x i‖ ≤ h⁻¹ := by
  have hr := radius_ge (Fintype.card_pos (α := D)) hh.le
  have hu := norm_deriv_le_of_lipschitz (x₀ := x i) (cut_axis hs hh q x i)
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr (hh.le.trans hr))] at hu
  exact hu.trans (inv_anti₀ hh hr)

theorem grad_mul_integrable (hs : s.DoublesTrace) (hh : 0 < h)
    (q : Coordinates d κ) (i : κ) {g : (κ → ℝ) → ℝ} (hg : Continuous g) :
    IntegrableOn (fun x => g x * grad s q h x i) (box κ h) := by
  simp only [grad,mul_add,← mul_assoc]
  have hi : IntegrableOn (fun x => g x * root h x) (box κ h) :=
    (hg.mul (root_cont _)).continuousOn.integrableOn_Icc
  exact Integrable.add
    (((hg.mul (partial_cont h i)).mul (cut_cont _ _ _)).continuousOn.integrableOn_Icc)
    (Integrable.mul_bdd hi (dc_meas s q h i).aestronglyMeasurable
      (Eventually.of_forall fun x => dc_bound hs hh q x i))

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.dc_meas
#print axioms QuantumLearning.Reset.CosinePrior.dc_bound
#print axioms QuantumLearning.Reset.CosinePrior.grad_mul_integrable
