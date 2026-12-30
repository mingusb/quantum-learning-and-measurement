import StopBridgeArcSchur
import CertOverlap
import UnitaryTester
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

def squareLaw (a : Y → ℂ) (y : Y) := ‖a y‖ ^ 2

def altLaw (b : X → Y → ℂ → ℂ) (x : X) (z : ℂ) (y : Y) := ‖b x y z‖ ^ 2

def affinity (P Q : Y → ℝ) := ∑ y, √(P y) * √(Q y)

def innerValue (a : Y → ℂ) (b : X → Y → ℂ → ℂ) (x : X) (z : ℂ) :=
  ∑ y, conj (a y) * b x y z

def calls (a : Y → ℂ) (n : Y → ℕ) := ∑ y, squareLaw a y * n y

structure PolynomialRecord (a : Y → ℂ) (b : X → Y → ℂ → ℂ) (n : Y → ℕ) (h : ℕ) : Prop where
  normalize : ∑ y, ‖a y‖^2 = 1
  sphere : ∀ x z, ‖z‖ = 1 → ∑ y, ‖b x y z‖^2 = 1
  agree : ∀ x y, b x y 1 = a y
  analytic : ∀ x y, AnalyticOnNhd ℂ (b x y) (closedBall 0 1)
  derivative : ∀ y, ∑ x, deriv (fun z => b x y z) 1 = (h:ℂ) * n y * a y

omit [Fintype X] in
theorem affinity_inner (a : Y → ℂ) (b : X → Y → ℂ → ℂ) (x : X) (z : ℂ) :
    ‖innerValue a b x z‖ ≤ affinity (squareLaw a) (altLaw b x z) := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [affinity,squareLaw,altLaw,Real.sqrt_sq (norm_nonneg _),norm_mul,Complex.norm_conj]

theorem affinity_bound {P Q : Y → ℝ} (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (h : ∑ i, P i = 1) (g : ∑ i, Q i = 1) : affinity P Q ≤ 1 := by
  refine (Real.sum_sqrt_mul_sqrt_le _ hp hq).trans_eq ?_
  rw [h,g,sqrt_one,one_mul]

theorem affinity_nonneg (P Q : Y → ℝ) : 0 ≤ affinity P Q :=
  sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

theorem block_bound (a c : I → ℂ) :
    ∑ i, √(squareLaw a i) * √(squareLaw c i) ≤
      √(∑ i, squareLaw a i) * √(∑ i, squareLaw c i) :=
  Real.sum_sqrt_mul_sqrt_le _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)

theorem grouped (P Q : Y × I → ℝ) (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i) :
    affinity P Q ≤ affinity (fun y => ∑ i, P (y,i)) (fun y => ∑ i, Q (y,i)) := by
  rw [affinity,Fintype.sum_prod_type,affinity]
  exact sum_le_sum fun _ _ => Real.sum_sqrt_mul_sqrt_le _ (fun _ => hp _) (fun _ => hq _)

#print axioms affinity_inner
#print axioms affinity_bound
#print axioms grouped
end Phase.Certification.Integrated
