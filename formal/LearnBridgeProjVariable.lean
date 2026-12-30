import LearnBridgeProjCenter

/-!
# Variance-sensitive orthogonal projection of independent full input vectors
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

def centeredCost (K : ℕ → ℝ) (j : ℕ) := (2^(2*j) * 2) * K j

def noiseCost (ι : Type) [Fintype ι] (K : ℕ → ℝ) (j : ℕ) :=
  count ι ^ (j+1) * momentCost (centeredCost K) j

theorem centeredCost_nn {K : ℕ → ℝ} (hK : ∀ j, 0 ≤ K j) (j : ℕ) :
    0 ≤ centeredCost K j :=
  mul_nonneg (by positivity) (hK _)

theorem noiseCost_nn (ι : Type) [Fintype ι] {K : ℕ → ℝ} (hK : ∀ j, 0 ≤ K j) (j : ℕ) :
    0 ≤ noiseCost ι K j :=
  mul_nonneg (pow_nonneg (count_nn _) _) (momentCost_nn (centeredCost_nn hK) _)

def random (L : Index ℓ → Law X) (F : X → Feature ι)
    (s : ℝ) (a : Index ℓ) (w : Index ℓ → X) :=
  project s (fun i => F (w i) - Original.mean (L i) F) a

theorem variable_bound [Nonempty ι] (L : Index ℓ → Law X) (F : X → Feature ι)
    (U : Index ℓ → Feature ι) (K : ℕ → ℝ) (W : Index ℓ → ℝ)
    (hK : ∀ j, 0 ≤ K j) (hW : ∀ i, 0 ≤ W i)
    (h : ∀ i j, (L i).avg (fun x => Original.size (F x-U i)^(2*j)) ≤ K j * W i^j)
    (s : ℝ) (a : Index ℓ) (j : ℕ) :
    (independent L).avg (fun w => Original.size (random L F s a w) ^ (2*j)) ≤
      noiseCost ι K j * (∑ i, entry s a i ^ 2 * W i)^j := by
  rw [noiseCost,mul_assoc]
  refine axis_total _ _ _ fun c => ?_
  let f (i : Index ℓ) := fluctuation (L i) F c (entry s a i)
  have hm (i : Index ℓ) (j : ℕ) :
      Samples.moment (L i) (f i) (2*j) ≤
        centeredCost K j * (entry s a i ^ 2 * W i)^j := by
    refine (fluctuation_bound (L i) F c (entry s a i) (U i) j).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h i j) (by positivity : 0 ≤ (2:ℝ)^(2*j) * 2))
      (by positivity : 0 ≤ (entry s a i ^ 2)^j)).trans_eq ?_
    rw [centeredCost,mul_pow]
    ring
  have hz (i : Index ℓ) : (L i).avg (f i) = 0 := fluctuation_zero _ _ _ _
  have hb := centered_bound (centeredCost_nn hK)
    (fun i => mul_nonneg (sq_nonneg _) (hW i)) hz hm j
  simp only [random,axis_project]
  exact hb

#print axioms variable_bound

end Project
end Dark
end QuantumLearning.Stationary
