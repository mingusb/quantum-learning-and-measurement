import BlockCut
import BlockTensor

/-!
# From a positive tester to conditional states

For matrices one can use the positive functional x ↦ Tr(Fᵧ x). The proof works
for any positive functional. Zero-probability outcomes are kept and carry zero
weight. We use the total state as an arbitrary fallback on those outcomes.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]
  {Ω : Type*} [Fintype I] [Fintype Ω]

namespace State

theorem pos_value {z : ℂ} (hz : 0 ≤ z) : (z.re : ℂ) = z := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp hz).2

variable (f : A →ₚ[ℂ] ℂ)

theorem zero_of_unit_zero (h : (f 1).re = 0) (x : A) : f x = 0 := by
  have h₀ : f 1 = 0 := by rw [← pos_value (map_nonneg f zero_le_one), h, Complex.ofReal_zero]
  have h₁ := PositiveLinearMap.norm_map_star_mul_sq_le f 1 x
  rw [star_one, one_mul, one_mul, h₀, norm_zero, zero_mul] at h₁
  exact norm_eq_zero.mp (by nlinarith only [h₁])

def rescale (h : (f 1).re ≠ 0) : State A where
  val :=
    { toFun := fun x => ((f 1).re)⁻¹ • f x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun c x => by rw [map_smul, smul_comm, RingHom.id_apply]
      monotone' := fun _ _ hxy => smul_le_smul_of_nonneg_left (f.mono hxy)
        (inv_nonneg.mpr (Complex.nonneg_iff.mp (map_nonneg f zero_le_one)).1) }
  one := by
    change (f 1).re⁻¹ • f 1 = 1
    rw [← Complex.coe_smul, Complex.ofReal_inv, smul_eq_mul]
    rw [pos_value (map_nonneg f zero_le_one)]
    exact inv_mul_cancel₀ (fun he => h (by rw [he, Complex.zero_re]))

def condition (fallback : State A) : State A := by
  classical
  exact if h : (f 1).re = 0 then fallback else rescale f h

theorem weighted (fallback : State A) (x : A) :
    ((f 1).re : ℂ) * (condition f fallback).val x = f x := by
  unfold condition
  split
  · rename_i h
    rw [h, Complex.ofReal_zero, zero_mul, zero_of_unit_zero f h]
  · rename_i h
    change ((f 1).re : ℂ) * ((f 1).re⁻¹ • f x) = f x
    rw [← Complex.coe_smul, Complex.ofReal_inv, smul_eq_mul]
    exact mul_inv_cancel_left₀ (by exact_mod_cast h) _

end State

/-- A finite-outcome tester. The order is a function of the outcome and can
include recorded feedback. Normalization and the causal cut law are separate. -/
structure Tester (Ω I A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] where
  effect : Ω → (A →ₚ[ℂ] ℂ)
  order : Ω → OrderOf I

namespace Tester

variable (t : Tester Ω I A) (m : Model D d) (w : Wires I D A)

def Normalized : Prop := ∑ y, t.effect y (w.power m.X) = 1

def p (y : Ω) : ℝ := (t.effect y (w.power m.X)).re

def tilted (y : Ω) : A →ₚ[ℂ] ℂ where
  toFun x := t.effect y (w.power m.S * x * w.power m.S)
  map_add' x z := by rw [mul_add, add_mul, map_add]
  map_smul' c x := by rw [mul_smul_comm, smul_mul_assoc, map_smul, RingHom.id_apply]
  monotone' := by
    intro x z h
    apply OrderHomClass.mono
    simpa only [(w.power_self m.selfS).star_eq] using star_left_conjugate_le_conjugate h (w.power m.S)

omit [Fintype Ω] in
theorem tilted_apply (y : Ω) (x : A) :
    t.tilted m w y x = t.effect y (w.power m.S * x * w.power m.S) := rfl

omit [Fintype Ω] in
theorem tilted_one (y : Ω) : t.tilted m w y 1 = t.effect y (w.power m.X) := by
  rw [tilted_apply, mul_one, Wires.power_mul, Model.X]

omit [Fintype Ω] in
theorem p_nonneg (y : Ω) : 0 ≤ t.p m w y := by
  rw [p, ← tilted_one]
  exact (Complex.nonneg_iff.mp (map_nonneg _ zero_le_one)).1

omit [Fintype Ω] in
theorem p_value (y : Ω) : (t.p m w y : ℂ) = t.effect y (w.power m.X) := by
  rw [p, ← tilted_one]
  exact State.pos_value (map_nonneg _ zero_le_one)

variable {t m w}

theorem p_sum (h : t.Normalized m w) : ∑ y, t.p m w y = 1 := by
  simpa only [Normalized, Complex.re_sum, Complex.one_re, p] using congrArg Complex.re h

def total (h : t.Normalized m w) : State A where
  val := ∑ y, t.tilted m w y
  one := by simpa [tilted_one, Normalized] using h

/-- The branch state ρᵧ, in functional form. -/
def post (h : t.Normalized m w) (y : Ω) : State A := State.condition (t.tilted m w y) (total h)

theorem weighted (h : t.Normalized m w) (y : Ω) (x : A) :
    (t.p m w y : ℂ) * (post h y).val x = t.effect y (w.power m.S * x * w.power m.S) := by
  rw [← tilted_apply]
  simpa only [p, post, tilted_one] using State.weighted (t.tilted m w y) (total h) x

theorem weighted_re (h : t.Normalized m w) (y : Ω) (x : A) :
    t.p m w y * (post h y).R x = (t.effect y (w.power m.S * x * w.power m.S)).re := by
  rw [← weighted h, Complex.re_ofReal_mul, State.R_eq]

variable (t)

/-- Summed effect on an event. -/
def event (s : Finset Ω) : A →ₗ[ℂ] ℂ where
  toFun x := ∑ y ∈ s, t.effect y x
  map_add' x z := by simp only [map_add, Finset.sum_add_distrib]
  map_smul' c x := by simp only [map_smul, Finset.smul_sum, RingHom.id_apply]

omit [Fintype I] [Fintype Ω] in
theorem event_apply (s : Finset Ω) (x : A) : t.event s x = ∑ y ∈ s, t.effect y x := rfl

def first (i j l : I) : Finset Ω :=
  univ.filter fun y => (t.order y).time i < (t.order y).time j ∧
    (t.order y).time i < (t.order y).time l

@[simp] theorem mem_first {i j l : I} {y : Ω} :
    y ∈ t.first i j l ↔ j ∈ later (t.order y) i ∧ l ∈ later (t.order y) i := by
  simp only [first, mem_filter, mem_univ, true_and, mem_later]

end Tester

#print axioms Tester.weighted

end QuantumLearning.Block

