import LearnBridgeFockCreation

/-!
# Differentiating powers and annihilating particles
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}

namespace Sector
variable (S : Sector E n)

def scale (n : ℕ) : ℂ := √(n+1:ℝ)

theorem scale_sq (n : ℕ) : scale n * scale n = (n:ℂ)+1 := by
  rw [scale,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  norm_cast

theorem scale_ne (n : ℕ) : scale n ≠ 0 := by
  unfold scale
  exact Complex.ofReal_ne_zero.mpr (by positivity)

def destroy (f : E) := (S.create f).adjoint

theorem destroy_power (f x : E) :
    S.destroy f (S.higher.power x) = (scale n * inner ℂ f x) • S.power x := by
  apply ext_inner_right ℂ
  intro u
  rw [destroy,ContinuousLinearMap.adjoint_inner_left,S.create_inner,inner_smul_left,
    map_mul,scale,Complex.conj_ofReal,inner_conj_symm,mul_assoc]

def tangent (x f : E) := deriv (fun t : ℂ => S.power (x + t • f)) 0

theorem has_tangent (x f : E) :
    HasDerivAt (fun t : ℂ => S.power (x + t • f)) (S.tangent x f) 0 :=
  (S.smooth x f).hasDerivAt

theorem derivative (x f : E) :
    S.higher.tangent x f = scale n • (S.create f (S.power x)) := by
  apply S.higher.detects
  intro y
  have h := (innerSL ℂ (S.higher.power y)).hasFDerivAt.comp_hasDerivAt 0 (S.higher.has_tangent x f)
  have h₁ : HasDerivAt (fun t : ℂ => inner ℂ y x + t * inner ℂ y f) (inner ℂ y f) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (inner ℂ y f)).const_add (inner ℂ y x)
  have he := h₁.pow (n+1)
  change HasDerivAt (fun t : ℂ => inner ℂ (S.higher.power y) (S.higher.power (x + t • f)))
    (inner ℂ (S.higher.power y) (S.higher.tangent x f)) 0 at h
  simp only [S.higher.kernel,inner_add_right,inner_smul_right] at h
  rw [h.unique he,inner_smul_right,S.create_inner,S.kernel,Nat.add_sub_cancel,
    zero_mul,add_zero,Nat.cast_add,Nat.cast_one]
  change _ = scale n * (scale n * _)
  rw [← mul_assoc (scale n),scale_sq]
  ring

#print axioms destroy_power
#print axioms derivative

end Sector
end Boson
end QuantumLearning.Stationary
