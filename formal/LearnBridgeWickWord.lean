import LearnBridgeWickReceiver

/-!
# Measurability of contour words for Bochner measurable controls
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Receiver

variable (R : Receiver ι H G)
variable {Y : Type} [MeasurableSpace Y]

theorem product_regular : RegularOn (fun _ : Y => R.product) := by
  intro l
  induction l with
  | nil => exact stronglyMeasurable_const
  | cons a l ih =>
    simp only [read,List.map_cons,product_cons,Timer.read]
    exact ((R.factor_strong a.label).comp_measurable a.measurable).mul ih

theorem value_regular : RegularOn (fun _ : Y => R.value) := by
  intro l
  exact (show Continuous (fun A : Operator H => inner ℂ R.input (A R.input)) by
    fun_prop).comp_stronglyMeasurable (R.product_regular l)

theorem word_regular : Regular R.word := by
  intro Z m l
  have h := (R.value_regular (Y := Z)).ordered (l ++ [Timer.fixed (middle ι)])
  simpa only [read,List.map_append,List.map_cons,List.map_nil,Timer.fixed,Timer.read,
    middle,word] using h

theorem word_tested : Tested R.word 1 :=
  ⟨R.word_regular,R.word_symmetric,fun _ => R.value_bound _⟩

#print axioms product_regular
#print axioms word_tested

end Receiver
end Wick
end QuantumLearning.Stationary
