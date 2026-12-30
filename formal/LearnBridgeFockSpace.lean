import LearnBridgeFockCCR
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Hilbert direct sum of all symmetric sectors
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

variable (E)

def layer : (n : ℕ) → Sector E n
  | 0 => Sector.ground E
  | n+1 => (layer n).higher

abbrev Grade (n : ℕ) := (layer E n).Space
abbrev Space := lp (Grade E) 2

variable {E}

def put (n : ℕ) : Grade E n →L[ℂ] Space E :=
  lp.singleContinuousLinearMap ℂ (Grade E) 2 n

theorem put_norm (n : ℕ) (v : Grade E n) : ‖put n v‖ = ‖v‖ :=
  lp.norm_single (by simp : (0:ℝ≥0∞) < 2) n v

theorem put_inner (n : ℕ) (v : Grade E n) (u : Space E) :
    inner ℂ (put n v) u = inner ℂ v (u n) :=
  lp.inner_single_left n v u

theorem get_put (n : ℕ) (v : Grade E n) : put n v n = v :=
  lp.single_apply_self 2 n v

theorem get_other (v : Grade E n) (h : m ≠ n) : put n v m = 0 :=
  lp.single_apply_ne 2 n v h

theorem adjoint_put (u : Space E) (n : ℕ) : (put n).adjoint u = u n := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,put_inner]

theorem put_series (u : Space E) : HasSum (fun n => put n (u n)) u :=
  lp.hasSum_single ENNReal.ofNat_ne_top u

omit [CompleteSpace H] in
theorem ext_put {L K : Space E →L[ℂ] H}
    (h : ∀ n (v : Grade E n), L (put n v) = K (put n v)) : L = K := by
  apply ContinuousLinearMap.ext
  intro u
  have hl := (put_series u).mapL L
  simp_rw [h] at hl
  exact hl.unique ((put_series u).mapL K)

def vacuum (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : Space E :=
  put 0 ((layer E 0).power 0)

theorem vacuum_norm (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ‖vacuum E‖ = 1 := by
  rw [vacuum,put_norm]
  exact norm_one (α := ℂ)

#print axioms ext_put
#print axioms vacuum_norm

end Boson
end QuantumLearning.Stationary
