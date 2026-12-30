import LearnBridgeDirectChain

/-!
# Sharp testing bound under arbitrary feedback with a fixed cap
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Direct
open scoped Classical
open ProductTest Calibration
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type} {μ ν : Measure Ω}

variable {Z I O : Type} {S : Menu Z} {x y : Z} {r N : ℕ}
    {f : I → O → ℝ} {K : Z → I → ℝ} {c : ℝ}

theorem Rate.policy (h : Rate S x y c) (hc : 0 ≤ c)
    (P : Policy S f r N K) (hf : ∀ i o, f i o ∈ Set.Icc (0:ℝ) 1) (i : I) :
    Bound (K x i) (K y i) (N*c) := by
  induction P with
  | finish o =>
    rw [Nat.cast_zero,zero_mul]
    exact Bound.same (hf i o)
  | lottery μ K hK _ ih =>
    exact Bound.mix (hK x i) (hK y i) ih
  | @step r N k D K tails ih =>
    rw [Nat.cast_add,add_mul]
    exact Bound.chain (h.batch D) (fun w => (tails w).unit hf y i) ih
  | cap _ hn _ ih =>
    exact ih.grow (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hc)

theorem Rate.adaptive (h : Rate S x y c) (hc : 0 ≤ c)
    (P : Policy S f r N K) (hf : ∀ i o, f i o ∈ Set.Icc (0:ℝ) 1) (i : I) :
    2*(K x i - K y i)^2 ≤ N*c :=
  (h.policy hc P hf i).pinsker (P.unit hf y i)

#print axioms Rate.adaptive

end Direct
end QuantumLearning.Stationary.Info
