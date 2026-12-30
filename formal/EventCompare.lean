import EventMillion

/-! # A larger comparator at the smaller budget

The proof permits a fault report and unlimited memory in the smaller
budget. The larger budget uses two qutrits and receives no fault reports.
The same class can also be used at both budgets. -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Pooled
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000
variable {n : ℕ} {J : Type} [Fintype J]

/-- An upper bound for all the candidates is also an upper bound on
the supremum. Here the constant 0.9101 is the pooled moment bound. -/
theorem best_pass_comparison (F : Substitution n J) (hn : n = 1000000)
    {A B : Labs n} (ha : Tests F A) (hb : Tests F B) :
    bestPass A 2000000 100 < 1/10000 ∧
    49999/50000 < bestPass B 2010000 100 ∧
    12333 < bestPass B 2010000 100 / bestPass A 2000000 100 ∧
    9998989/10000000 < bestPass B 2010000 100 - bestPass A 2000000 100 ∧
    49995*(1-bestPass B 2010000 100) < 1-bestPass A 2000000 100 := by
  have hl := lt_of_le_of_lt (ha.low hn)
    (by norm_num : (0.9101:ℝ)^100 < 810796/10000000000)
  have hu := hb.high hn
  refine ⟨by linarith only [hl],hu,(lt_div_iff₀ (ha.positive 2000000 100)).2 ?_,?_,?_⟩
  all_goals linarith only [hl,hu]

theorem flag_comparison (F : Substitution n J) (hn : n = 1000000) :
    0 < bestPass (Run (n:=n)) 2000000 100 ∧
    bestPass (Run (n:=n)) 2000000 100 < 1/10000 ∧
    49999/50000 < bestPass (programClass F) 2010000 100 ∧
    12333 < bestPass (programClass F) 2010000 100 / bestPass (Run (n:=n)) 2000000 100 ∧
    9998989/10000000 < bestPass (programClass F) 2010000 100 - bestPass (Run (n:=n)) 2000000 100 ∧
    49995*(1-bestPass (programClass F) 2010000 100) < 1-bestPass (Run (n:=n)) 2000000 100 :=
  ⟨(pooled_tests F).positive _ _,
   best_pass_comparison F hn (pooled_tests F) (program_class_tests F)⟩

/-- The denominator is strictly positive. The reported factor comes
from an explicit fixed program that never receives a fault flag. -/
theorem fixed_program_ratio (F : Substitution n J) (hn : n = 1000000) :
    Circuit.fits emptyHold (readList admissible242 n 10000) 2010000 ∧
    (∀ z, 49999/50000 < passAt F z admissible242 100 10000) ∧
    (∀ z, 12333 < passAt F z admissible242 100 10000 / bestPass (Run (n:=n)) 2000000 100) := by
  have h := pooled_tests F
  refine ⟨?_,fun z => million_program F z hn,?_⟩
  · rw [show 2010000 = 2*n+10000 by omega]
    exact read_fits _ _ _
  · intro z
    apply (lt_div_iff₀ (h.positive 2000000 100)).2
    have hl := lt_of_le_of_lt (h.low hn)
      (by norm_num : (0.9101:ℝ)^100 < 810796/10000000000)
    linarith only [hl, million_program F z hn]

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.best_pass_comparison
#print axioms QuantumLearning.GateTetra.Retry.flag_comparison
#print axioms QuantumLearning.GateTetra.Retry.fixed_program_ratio
