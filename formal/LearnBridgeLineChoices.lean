import LearnBridgeLineDensity

/-!
# Single-trial and finite lottery constructors for the batch semantics
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Info
open ProductTest Samples

variable {Z I O : Type} {S : Menu Z} {f : I → O → ℝ} {K : Z → I → ℝ}
    {r N k : ℕ} {Y : Type} [Fintype Y]

def batchOne {P : Z → Law Y} (h : S _ P) : Batch S 1 where
  Ω _ := Y
  finite _ := inferInstance
  law _ := P
  allowed _ := h

theorem Policy.single {P : Z → Law Y} (h : S _ P)
    {Q : Y → Z → I → ℝ} (hq : ∀ y, Policy S f r N (Q y)) :
    Policy S f (r+1) (N+1) (fun z i => (P z).avg (fun y => Q y z i)) := by
  let R := batchOne h
  have hh := Policy.step R (fun y => Q (y 0)) (fun y => hq (y 0))
  rw [Nat.add_comm 1 N] at hh
  have he (z : Z) (i : I) :
      (R.run z).avg (fun y => Q (y 0) z i) = (P z).avg (fun y => Q y z i) :=
    independent_one (fun j => R.law j z) 0 (fun y => Q y z i)
  simp_rw [he] at hh
  exact hh

def drawn (P : Law (Fin k)) : Measure (Fin k) :=
  ∑ i, ENNReal.ofReal (P.p i) • Measure.dirac i

instance drawn_prob (P : Law (Fin k)) : IsProbabilityMeasure (drawn P) where
  measure_univ := by
    rw [drawn,sum_apply]
    simp only [smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => P.pos i),P.total,ENNReal.ofReal_one]

theorem drawn_int (P : Law (Fin k)) (g : Fin k → ℝ) :
    (∫ i, g i ∂drawn P) = P.avg g := by
  rw [drawn,integral_finsetSum_measure (fun i _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  exact sum_congr rfl fun i _ => by
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (P.pos i),smul_eq_mul]

theorem Policy.random (P : Law (Fin k)) {Q : Fin k → Z → I → ℝ}
    (hq : ∀ y, Policy S f r N (Q y)) :
    Policy S f r N (fun z i => P.avg (fun y => Q y z i)) := by
  simp_rw [← drawn_int]
  exact Policy.lottery (drawn P) Q (fun _ _ => integrable_finsetSum_measure.mpr fun i _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top) hq

#print axioms Policy.single
#print axioms Policy.random

end Info
end QuantumLearning.Stationary
