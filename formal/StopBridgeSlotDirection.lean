import StopBridgeSlotTangent
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

open Phase.Metrology
variable {U Z : Mat D} {F : Operation (Slots m D) B} {f : ℝ → Mat D} {t : ℝ}

theorem linear_curve (T : Operation A B) {g : ℝ → Mat A} {Y : Mat A}
    (hg : HasDerivAt g Y t) : HasDerivAt (fun x => T (g x)) (T Y) t :=
  ((LinearMap.toContinuousLinearMap T).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hg

theorem choi_along (he : f t = U) (hf : HasDerivAt f Z t) :
    HasDerivAt (fun x => choiOp (f x)) (fderiv ℝ choiOp U Z) t := by
  subst U
  exact (smooth_choi (f t)).hasFDerivAt.comp_hasDerivAt t hf

theorem original_along (he : f t = U) (hf : HasDerivAt f Z t)
    (F : Operation (Slots m D) B) :
    HasDerivAt (original F ∘ f)
      (F (tangent m (choiOp U) (fderiv ℝ choiOp U Z))) t := by
  have ht := copies_derivative (choi_along he hf) m
  rw [he] at ht
  exact linear_curve F ht

theorem effective_along (hm : 0 < m) (hu : Uᴴ * U = 1)
    (he : f t = U) (hf : HasDerivAt f Z t) (F : Operation (Slots m D) B) :
    HasDerivAt (effective U F ∘ f)
      (F (tangent m (choiOp U) (fderiv ℝ choiOp U Z))) t := by
  have hp : pureGate m U (f t) = U := by rw [he,pureGate_nominal hu]
  have hh := choi_along hp (along hm hu he hf)
  rw [map_nsmul] at hh
  have hd := linear_curve (average U F) hh
  rw [cancellation hm] at hd
  exact hd

#print axioms original_along
#print axioms effective_along
end Phase.Radius.Slot
