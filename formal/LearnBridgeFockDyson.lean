import LearnBridgeFockTower

/-!
# Dyson bounds independent of the particle cutoff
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
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}

namespace Tower
variable (T : Tower H a)

theorem one_more (k q n : ℕ) (t : ℝ) :
    ‖T.drive k t * T.piece k q n t‖ ≤ a * √((q:ℝ)+n+1) * ‖T.piece k q n t‖ := by
  have hh : T.drive k t * T.piece k q n t =
      (T.drive k t * T.clip (q+n)) * T.piece k q n t := by rw [mul_assoc,T.piece_support]
  rw [hh]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (by simpa using T.size (q+n) k t) (norm_nonneg _))

theorem piece_bound (k q n : ℕ) (ht : 0 ≤ t) :
    ‖T.piece k q n t‖ ≤ Boson.size (a*t) q n := by
  induction n generalizing t with
  | zero =>
    rw [T.piece_zero]
    simpa [Boson.size,levelSize,bound] using T.contract q
  | succ n ih =>
    have he := bound_antiderivative a ht n
    simp only [sub_zero] at he
    rw [piece_next,Boson.size,← he,← integral_const_mul]
    have hi : Continuous (fun t => levelSize q (n+1) * (a * bound (a*t) n)) := by
      unfold bound
      fun_prop
    refine norm_integral_le_of_norm_le (hi.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    refine (T.one_more k q n s).trans ((mul_le_mul_of_nonneg_left (ih hs.1)
      (mul_nonneg T.rate (Real.sqrt_nonneg _))).trans_eq ?_)
    rw [level_succ,Boson.size]
    ring

theorem drive_piece (k q n : ℕ) (ht : 0 ≤ t) :
    ‖T.drive k t * T.piece k q n t‖ ≤ a * weighted (a*t) q n := by
  rw [weighted,← mul_assoc]
  exact (T.one_more k q n t).trans (mul_le_mul_of_nonneg_left (T.piece_bound k q n ht)
    (mul_nonneg T.rate (Real.sqrt_nonneg _)))

def term (q n : ℕ) : ℝ → Op H := T.piece (q+n) q n

theorem term_late (h : q+n ≤ k) (t : ℝ) : T.piece k q n t = T.term q n t :=
  T.piece_stable h le_rfl _

theorem term_sum (q : ℕ) (ht : 0 ≤ t) :
    Summable (fun n => T.term q n t) :=
  .of_norm_bounded (size_summable (mul_nonneg T.rate ht) q)
    (fun n => T.piece_bound (q+n) q n ht)

theorem clip_sum (k q : ℕ) (ht : 0 ≤ t) :
    HasSum (fun n => T.piece k q n t) (evolve (T.drive k) 0 t * T.clip q) :=
  (evolve_sum (T.bounded k) ht).mul_right _

#print axioms piece_bound
#print axioms drive_piece
#print axioms term_sum

end Tower
end Boson
end QuantumLearning.Stationary
