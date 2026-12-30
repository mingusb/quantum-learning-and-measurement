import StopBridgeBinaryConfidence
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
namespace Transcript

variable {X Y : Type} [Fintype X] [Fintype Y]
    {P Q : X → ℝ} {R S : Y → ℝ} {p q d η : ℝ}

structure Horizon where
  mass : ℕ → ℝ
  pass : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ pass n
  included : ∀ n, pass n ≤ mass n
  total : HasSum mass 1

namespace Horizon
variable (T : Horizon)

def approval := ∑' n, T.pass n
def accepted (N : ℕ) := ∑ n ∈ range (N+1), T.pass n
def consumed (N : ℕ) := ∑' n, (min n N:ℕ) * T.mass n
def mean := ∑' n : ℕ, (n:ℝ) * T.mass n
def finite := Summable fun n : ℕ => (n:ℝ) * T.mass n

theorem mass_nonneg (n : ℕ) : 0 ≤ T.mass n := (T.nonneg n).trans (T.included n)

theorem pass_summable : Summable T.pass :=
  Summable.of_nonneg_of_le T.nonneg T.included T.total.summable

theorem approval_mem : T.approval ∈ Set.Icc (0:ℝ) 1 :=
  ⟨tsum_nonneg T.nonneg, (T.pass_summable.tsum_le_tsum T.included
    T.total.summable).trans_eq T.total.tsum_eq⟩

theorem accepted_le (N : ℕ) : T.accepted N ≤ T.approval :=
  T.pass_summable.sum_le_tsum _ fun n _ => T.nonneg n

theorem accepted_mem (N : ℕ) : T.accepted N ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg fun n _ => T.nonneg n,(T.accepted_le N).trans T.approval_mem.2⟩

theorem accepted_limit : Tendsto T.accepted atTop (𝓝 T.approval) :=
  T.pass_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem consumed_summable (N : ℕ) :
    Summable fun n => (min n N:ℕ) * T.mass n :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Nat.cast_nonneg _) (T.mass_nonneg n))
    (fun n => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right n N)) (T.mass_nonneg n))
    (T.total.summable.mul_left (N:ℝ))

theorem consumed_nonneg (N : ℕ) : 0 ≤ T.consumed N :=
  tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (T.mass_nonneg n)

theorem consumed_le (h : T.finite) (N : ℕ) : T.consumed N ≤ T.mean :=
  (T.consumed_summable N).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left n N)) (T.mass_nonneg n)) h

theorem mean_nonneg (h : T.finite) : 0 ≤ T.mean :=
  (T.consumed_nonneg 0).trans (T.consumed_le h 0)

#print axioms approval_mem
#print axioms accepted_limit
#print axioms consumed_le
end Horizon
end Transcript
end Phase.Certification.Integrated
