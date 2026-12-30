import LearnBridgeProjNoise

/-!
# The actual first-batch estimator, its bias decomposition and power error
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

variable {m : ℝ}

def combineCost (ι : Type) [Fintype ι] (p : ℕ) := Original.dimension ι ^ p * 2 ^ p

theorem combineCost_nn (ι : Type) [Fintype ι] (p : ℕ) :
    0 ≤ combineCost ι p := by unfold combineCost Original.dimension; positivity

theorem euclidean_pair (U V : Feature ι) (p : ℕ) :
    Original.size (U+V)^p ≤ combineCost ι p * (Original.size U^p + Original.size V^p) := by
  have hd : 0 ≤ Original.dimension ι := Real.sqrt_nonneg _
  have h : ‖U+V‖ ≤ Original.size U + Original.size V :=
    (norm_add_le _ _).trans (add_le_add (Original.norm_size _) (Original.norm_size _))
  refine (pow_le_pow_left₀ (Original.size_nonneg _) (Original.size_upper _) p).trans ?_
  rw [mul_pow,combineCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (power_pair (norm_nonneg _) (Original.size_nonneg _)
    (Original.size_nonneg _) h p) (by positivity)

abbrev BatchData (B : BinaryDevice) (ι : Type) (s t : ℝ) (ℓ : ℕ) :=
  Index ℓ → Data ι (trials B s t ℓ)

def observeBatch (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (s t : ℝ)
    (ℓ : ℕ) : Law (BatchData B ι s t ℓ) :=
  independent (sample B T P (batch B s t ℓ))

def estimator (B : BinaryDevice) (T : Tuning M G) (s t : ℝ) (ℓ : ℕ)
    (w : BatchData B ι s t ℓ) : Index ℓ → Feature ι :=
  project s fun i => Original.read B T (w i)

def error (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (s t : ℝ)
    (a : Index ℓ) (w : BatchData B ι s t ℓ) :=
  estimator B T s t ℓ w a - project s (field P ℓ) a

theorem error_zero (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (h : ¬Active s ℓ) (a : Index ℓ) (w : BatchData B ι s t ℓ) :
    error B T P s t a w = 0 := by
  rw [error,estimator,project_zero h,project_zero h,sub_zero]

theorem expansion (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (a : Index ℓ) (w : BatchData B ι s t ℓ) :
    error B T P s t a w =
      random (sample B T P (batch B s t ℓ)) (Original.read B T) s a w +
      project s (shift B T P (batch B s t ℓ)) a := by
  let f (i : Index ℓ) := Original.read B T (w i)
  let g : Index ℓ → Feature ι := expected B T P (batch B s t ℓ)
  change project s f a - project s (field P ℓ) a =
    project s (f-g) a + project s (g-field P ℓ) a
  rw [project_sub,project_sub,Pi.sub_apply,Pi.sub_apply]
  abel

#print axioms euclidean_pair
#print axioms expansion

end Project
end Dark
end QuantumLearning.Stationary
