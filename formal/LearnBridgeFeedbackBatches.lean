import LearnBridgeInformationTensor

/-!
# Independent batches, randomization, adaptive choices and a deterministic pathwise cap
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Info
open ProductTest Samples

variable {X Y I T : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype T]
    {a b c p q δ ε h : ℝ} {r k N : ℕ} {U : T → Type} [∀ i, Fintype (U i)]

variable {Z O : Type} 

abbrev Menu (Z : Type) := ∀ (X : Type) [Fintype X], (Z → Law X) → Prop

structure Batch (S : Menu Z) (k : ℕ) where
  Ω : Fin k → Type
  finite : ∀ j, Fintype (Ω j)
  law : letI := finite; ∀ j, Z → Law (Ω j)
  allowed : letI := finite; ∀ j, S _ (law j)

attribute [instance] Batch.finite

variable {S : Menu Z}

namespace Batch

variable (D : Batch S k)
abbrev Record := ∀ j, D.Ω j

def run (z : Z) : Law D.Record := independent fun j => D.law j z

theorem distance (x y : Z) :
    (D.run x).distance (D.run y) ≤ ∑ j, (D.law j x).distance (D.law j y) :=
  independent_distance _ _

theorem distance_sum {x y : I → Z} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P →
      ∑ i, w i * (P (x i)).distance (P (y i)) ≤ c) :
    ∑ i, w i * (D.run (x i)).distance (D.run (y i)) ≤ k*c := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (D.distance (x i) (y i)) (hw i)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum fun j _ => h _ _ (D.allowed j)).trans_eq (by simp)

theorem full_run (h : ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P →
    ∀ z, full (P z)) (z : Z) :
    full (D.run z) :=
  product_full _ (fun j => h _ _ (D.allowed j) z)

theorem entropy (h : ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P →
    ∀ z, full (P z)) (x y : Z) :
    divergence (D.run x) (D.run y) = ∑ j, divergence (D.law j x) (D.law j y) :=
  independent_entropy _ _ (fun j => h _ _ (D.allowed j) x) (fun j => h _ _ (D.allowed j) y)

theorem entropy_sum {x y : I → Z}
    (hf : ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P → ∀ z, full (P z))
    (h : ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P →
      ∑ i, divergence (P (x i)) (P (y i)) ≤ c) :
    ∑ i, divergence (D.run (x i)) (D.run (y i)) ≤ k*c := by
  simp_rw [D.entropy hf]
  rw [sum_comm]
  exact (sum_le_sum fun j _ => h _ _ (D.allowed j)).trans_eq (by simp)

end Batch

inductive Policy (S : Menu Z) (f : I → O → ℝ) :
    ℕ → ℕ → (Z → I → ℝ) → Prop where
  | finish (o : O) : Policy S f 0 0 (fun _ i => f i o)
  | lottery {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
      {r N : ℕ} (K : Y → Z → I → ℝ)
      (meas : ∀ z i, Integrable (fun y => K y z i) μ)
      (tail : ∀ y, Policy S f r N (K y)) :
      Policy S f r N (fun z i => ∫ y, K y z i ∂μ)
  | step {r N k : ℕ} (D : Batch S k) (K : D.Record → Z → I → ℝ)
      (tail : ∀ y, Policy S f r N (K y)) :
      Policy S f (r+1) (k+N) (fun z i => (D.run z).avg (fun y => K y z i))
  | cap {r N r' N' : ℕ} {K : Z → I → ℝ} (hr : r ≤ r') (hn : N ≤ N')
      (prior : Policy S f r N K) : Policy S f r' N' K

variable {f : I → O → ℝ} {K : Z → I → ℝ}

omit [Fintype I] in
theorem Policy.unit (P : Policy S f r N K) (hf : ∀ i o, f i o ∈ Set.Icc (0:ℝ) 1) :
    ∀ z i, K z i ∈ Set.Icc (0:ℝ) 1 := by
  induction P with
  | finish o => exact fun _ i => hf i o
  | lottery μ K hi _ ih =>
    intro z i
    refine ⟨integral_nonneg fun y => (ih y z i).1,?_⟩
    exact (integral_mono (hi z i) (integrable_const (1:ℝ)) (fun y => (ih y z i).2)).trans_eq
      (by simp)
  | step D K _ ih =>
    exact fun z i => ⟨Law.nonneg _ (fun y => (ih y z i).1),Law.upper _ fun y => (ih y z i).2⟩
  | cap _ _ _ ih => exact ih

#print axioms Batch.distance_sum
#print axioms Batch.entropy_sum
#print axioms Policy.unit

end Info
end QuantumLearning.Stationary
