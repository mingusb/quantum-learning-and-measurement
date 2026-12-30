import LearnBridgeSampleBlocks

/-!
# Exact fourth centered moment of any finite iid sum
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Samples
open Calibration ProductTest
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k m : ℕ}

def moment (L : Law X) (f : X → ℝ) (n : ℕ) := L.avg fun x => f x ^ n

theorem moment_nonneg (L : Law X) (f : X → ℝ) {n : ℕ} (hn : Even n) :
    0 ≤ moment L f n :=
  L.nonneg (fun x => hn.pow_nonneg (f x))

theorem moment_two (h : L.avg f = 0) (k : ℕ) :
    moment (iid L k) (total f) 2 = k * moment L f 2 := by
  unfold moment
  induction k with
  | zero => simp [total,Law.avg]
  | succ k ih =>
    rw [iid,cube_cons]
    change L.avg (fun x => (iid L k).avg (fun w => total f (Fin.cons x w) ^ 2)) = _
    simp_rw [total_cons,add_sq,Law.add,Law.left,Law.const,total_mean h,mul_zero]
    rw [Law.const,ih,Nat.cast_succ]
    ring

theorem expand4 (x y : ℝ) : (x+y)^4 =
    x^4 + 4 * (x^3 * y) + 6 * (x^2 * y^2) + 4 * (x * y^3) + y^4 := by ring

theorem moment_add4 {Z : Type} [Fintype Z] {N : Law Z} {g : Z → ℝ}
    (h : L.avg f = 0) (hg : N.avg g = 0) :
    L.avg (fun x => N.avg (fun y => (f x + g y)^4)) =
      moment L f 4 + 6 * (moment L f 2 * moment N g 2) + moment N g 4 := by
  simp only [expand4,Law.add,Law.left,Law.const,hg,mul_zero,add_zero,Law.right,h,zero_mul,moment]

theorem moment_four (h : L.avg f = 0) (k : ℕ) :
    moment (iid L k) (total f) 4 =
      k * moment L f 4 + 3 * k * ((k:ℝ) - 1) * (moment L f 2)^2 := by
  induction k with
  | zero => simp [moment,total,Law.avg]
  | succ k ih =>
    rw [moment,iid,cube_cons]
    change L.avg (fun x => (iid L k).avg (fun w => total f (Fin.cons x w) ^ 4)) = _
    simp_rw [total_cons]
    rw [moment_add4 h (total_mean h k),moment_two h,ih,Nat.cast_succ]
    ring

#print axioms moment_two
#print axioms moment_add4
#print axioms moment_four

end Samples
end QuantumLearning.Stationary
