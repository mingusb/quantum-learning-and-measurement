import LearnBridgeCalibrationPhysical
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coherent finite branches and their orthogonal resolution
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

variable {l r b : ℝ} {ι : Type} [Fintype ι] {R U : ι → Type}
  [∀ i, NormedAddCommGroup (R i)] [∀ i, InnerProductSpace ℂ (R i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]

abbrev Stack (R : ι → Type) := PiLp 2 R

def exitAt (i : ι) : Stack R →L[ℂ] R i := PiLp.proj 2 R i

def enter (L : ∀ i, H →L[ℂ] R i) : H →L[ℂ] Stack R :=
  (PiLp.continuousLinearEquiv 2 ℂ R).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi L)

def branches (L : ∀ i, R i →L[ℂ] U i) : Stack R →L[ℂ] Stack U :=
  enter fun i => (L i).comp (exitAt i)

omit [Fintype ι] in
theorem exit_enter (L : ∀ i, H →L[ℂ] R i) (x : H) (i : ι) :
    exitAt i (enter L x) = L i x := rfl

theorem exit_branches (L : ∀ i, R i →L[ℂ] U i) (x : Stack R) (i : ι) :
    exitAt i (branches L x) = L i (exitAt i x) := rfl

theorem branches_small {L : ∀ i, R i →L[ℂ] U i} (h : ∀ i, ‖L i‖ ≤ 1) :
    ‖branches L‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Stack,PiLp.norm_sq_eq_of_L2]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact ((L i).le_of_opNorm_le (h i) (exitAt i x)).trans_eq (one_mul _)

theorem send_comp (B : G →L[ℂ] F) (A : H →L[ℂ] G) (v : Joint E H) :
    send B (send A v) = send (B.comp A) v := by
  have he : (send (E := E) B).comp (send A) = send (B.comp A) := by
    apply Joint.ext
    intro x h
    simp only [ContinuousLinearMap.comp_apply,send_atom]
  exact DFunLike.congr_fun he v

def Splits (v w : Joint E (Stack R)) :=
  inner ℂ v w = ∑ i, inner ℂ (send (exitAt i) v) (send (exitAt i) w)

theorem Splits.symm {v w : Joint E (Stack R)} (h : Splits v w) : Splits w v := by
  unfold Splits at h ⊢
  have he := congrArg (starRingEnd ℂ) h
  simpa only [map_sum,inner_conj_symm] using he

theorem Splits.extend (v : Joint E (Stack R)) (h : ∀ x y, Splits v (atom x y))
    (w : Joint E (Stack R)) : Splits v w := by
  have hh : innerSL ℂ v =
      ∑ i, (innerSL ℂ (send (exitAt i) v)).comp (send (exitAt i)) := by
    apply Joint.ext
    intro x y
    rw [sum_apply]
    exact h x y
  have he := DFunLike.congr_fun hh w
  rw [sum_apply] at he
  exact he

theorem splits_pure (v w : E) (x y : Stack R) : Splits (atom v x) (atom w y) := by
  simp only [Splits,send_atom]
  simp only [atom,Completion.inner_coe,TensorProduct.inner_tmul,
    PiLp.inner_apply,mul_sum]
  rfl

theorem splits_all (v w : Joint E (Stack R)) : Splits v w :=
  Splits.extend v (fun x y => (Splits.extend (atom x y)
    (fun z u => splits_pure x z y u) v).symm) w

theorem mass_split (v : Joint E (Stack R)) :
    ‖v‖^2 = ∑ i, ‖send (exitAt i) v‖^2 := by
  have h := congrArg RCLike.re (show inner ℂ v v = _ from (splits_all v v))
  simpa only [map_sum,inner_self_eq_norm_sq] using h

#print axioms branches_small
#print axioms send_comp
#print axioms mass_split

end Feedback
end QuantumLearning.Control
