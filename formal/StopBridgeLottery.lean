import StopBridgeScheduledBound
import StopBridgeCovariance
import Mathlib.Analysis.Convex.Birkhoff
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

abbrev Label (p : ℕ) := Equiv.Perm (Fin p)

/-- Randomly relabel the retained scales so that each incoming
coordinate has its original mean square. The weights are amplitudes. -/
structure Lottery (x y : Profile p) (B : Type) [Fintype B] where
  weight : B → ℝ
  label : B → Label p
  positive : ∀ b, 0 < weight b
  unit : ∑ b, weight b ^ 2 = 1
  balance : ∀ i, ∑ b, weight b ^ 2 * x (label b i) = y i

theorem lottery_equal (y : Profile p) :
    ∃ (B : Type) (_ : Fintype B), Nonempty (Lottery y y B) := by
  refine ⟨Unit,inferInstance,⟨⟨fun _ => 1,fun _ => Equiv.refl _,fun _ => zero_lt_one,?_,?_⟩⟩⟩
  · simp
  · simp

theorem restrict_positive {B : Type} [Fintype B] (w : B → ℝ) (hw : ∀ b, 0 ≤ w b)
    (f : B → ℝ) :
    ∑ b : {b // 0 < w b}, w b * f b = ∑ b, w b * f b := by
  let s := univ.filter (fun b => 0 < w b)
  rw [← sum_subtype s (fun b => show b ∈ s ↔ 0 < w b by simp [s]) (fun b => w b * f b)]
  refine sum_filter_of_ne ?_
  intro b _ h
  exact (hw b).lt_of_ne' (left_ne_zero_of_mul h)

theorem lottery_of_matrix {x y : Profile p} {M : Matrix (Fin p) (Fin p) ℝ}
    (hm : M ∈ doublyStochastic ℝ (Fin p)) (hy : M *ᵥ x = y) :
    ∃ (B : Type) (_ : Fintype B), Nonempty (Lottery x y B) := by
  obtain ⟨w,hw,ht,hs⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hm
  refine ⟨{b // 0 < w b},inferInstance,⟨⟨fun b => Real.sqrt (w b),Subtype.val,
    fun b => Real.sqrt_pos.mpr b.property,?_,?_⟩⟩⟩
  · simpa only [Real.sq_sqrt (hw _),mul_one,ht] using
      (restrict_positive w hw (fun _ => 1)).trans (by simpa using ht)
  intro i
  simp only [Real.sq_sqrt (hw _)]
  rw [restrict_positive w hw (fun b => x (b i)),← hy,← hs,Matrix.sum_mulVec,Finset.sum_apply]
  simp only [Matrix.smul_mulVec,Pi.smul_apply,Matrix.permMatrix_mulVec,Function.comp_apply,
    smul_eq_mul]

#print axioms lottery_of_matrix
end Phase.MemorySchedule
