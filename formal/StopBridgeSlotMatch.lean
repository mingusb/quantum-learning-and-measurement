import StopBridgeSlotSmooth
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

theorem along_line (G : Mat D → Mat B) (h : Differentiable ℝ G) (U Z : Mat D) :
    HasDerivAt (G ∘ fun t : ℝ => U + t • Z) (fderiv ℝ G U Z) 0 := by
  have hh := (h _).hasFDerivAt.comp_hasDerivAt 0 (ray_deriv U Z)
  simpa only [zero_smul,add_zero] using hh

theorem original_formula (F : Operation (Slots m D) B) (U Z : Mat D) :
    fderiv ℝ (original F) U Z = F (tangent m (choiOp U) (fderiv ℝ choiOp U Z)) :=
  (along_line _ (smooth_original F) U Z).unique
    (original_along (by simp) (ray_deriv U Z) F)

theorem effective_formula (hm : 0 < m) (hu : Uᴴ * U = 1)
    (F : Operation (Slots m D) B) (Z : Mat D) :
    fderiv ℝ (effective U F) U Z = F (tangent m (choiOp U) (fderiv ℝ choiOp U Z)) :=
  (along_line _ (smooth_effective U F) U Z).unique
    (effective_along hm hu (by simp) (ray_deriv U Z) F)

theorem derivative_eq (hm : 0 < m) (hu : Uᴴ * U = 1)
    (F : Operation (Slots m D) B) :
    fderiv ℝ (effective U F) U = fderiv ℝ (original F) U := by
  apply ContinuousLinearMap.ext
  intro Z
  rw [original_formula,effective_formula hm hu]

theorem local_match (hm : 0 < m) (hu : Uᴴ * U = 1) (F : Operation (Slots m D) B) :
    Matches U (effective U F) (original F) := by
  refine ⟨nominal hm hu F,?_⟩
  intro E _ _ x g hg _ h
  have ha : HasFDerivAt (effective U F) (fderiv ℝ (original F) U) (g x) := by
    rw [hg,← derivative_eq hm hu]
    exact (smooth_effective U F U).hasFDerivAt
  have hb : HasFDerivAt (original F) (fderiv ℝ (original F) U) (g x) := by
    rw [hg]
    exact (smooth_original F U).hasFDerivAt
  exact ⟨_,ha.comp x h.hasFDerivAt,hb.comp x h.hasFDerivAt⟩

#print axioms original_formula
#print axioms effective_formula
#print axioms derivative_eq
#print axioms local_match
end Phase.Radius.Slot
