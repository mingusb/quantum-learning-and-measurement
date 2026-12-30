import StopBridgeSlotDirection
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

theorem entries (m : ℕ) (u v : Fin m → D) (s : Finset (Fin m)) :
    Differentiable ℝ (fun X : Mat D => ∏ i ∈ s, X (u i) (v i)) := by
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have hh : Differentiable ℝ (fun X : Mat D => X (u i) (v i)) :=
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ (u i) (v i))).differentiable
    exact hh.mul ih

theorem smooth_copies (m : ℕ) : Differentiable ℝ (copies (n:=D) m) := by
  intro X
  have hh : DifferentiableAt ℝ
      (fun Z : Mat D => fun i j => copies m Z i j) X :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => entries m i j univ X
  exact hh

omit [Fintype B] [DecidableEq B] in
theorem smooth_original (F : Operation (Slots m D) B) :
    Differentiable ℝ (original F) :=
  (smooth_linear F).comp ((smooth_copies m).comp smooth_choi)

omit [Fintype B] [DecidableEq B] in
theorem smooth_effective (U : Mat D) (F : Operation (Slots m D) B) :
    Differentiable ℝ (effective U F) :=
  (smooth_linear (average U F)).comp (smooth_choi.comp (smooth_power m U))

theorem ray_deriv (U Z : Mat D) :
    HasDerivAt (fun t : ℝ => U + t • Z) Z 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const Z).const_add U

#print axioms smooth_copies
#print axioms smooth_original
#print axioms smooth_effective
end Phase.Radius.Slot
