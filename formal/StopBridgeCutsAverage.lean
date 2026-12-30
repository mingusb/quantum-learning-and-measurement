import StopBridgeAdaptive
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}

namespace averaged
variable {f g : X → ℝ → ℝ≥0∞} {m : ℝ≥0∞}

theorem constant (hq : Law q) (m : ℝ≥0∞) :
    averaged q (fun _ _ => m) = m := by
  simp only [averaged,setLIntegral_const,volume_Icc,show (4:ℝ)-3 = 1 by norm_num,
    ENNReal.ofReal_one,mul_one,← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hq.pos x),hq.total,one_mul]

theorem lower (hq : Law q) (hf : ∀ x, ∀ t ∈ Set.Icc (3:ℝ) 4, m ≤ f x t) :
    m ≤ averaged q f := by
  rw [← constant hq m]
  exact sum_le_sum fun x _ => mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc (hf x))

theorem add (hf : ∀ x, Measurable (f x)) (g : X → ℝ → ℝ≥0∞) :
    averaged q (fun x t => f x t + g x t) = averaged q f + averaged q g := by
  unfold averaged
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [lintegral_add_left (hf x),mul_add]

theorem weighted {g : Y → X → ℝ → ℝ≥0∞} (hg : ∀ y x, Measurable (g y x))
    (p : Y → ℝ≥0∞) :
    averaged q (fun x t => ∑ y, p y * g y x t) = ∑ y, p y * averaged q (g y) := by
  unfold averaged
  simp only [Finset.mul_sum]
  rw [sum_comm (f:=fun y x => p y * (ENNReal.ofReal (q x) *
    ∫⁻ t in Set.Icc (3:ℝ) 4, g y x t))]
  refine sum_congr rfl fun x _ => ?_
  rw [lintegral_finsetSum _ (fun y _ => (hg y x).const_mul (p y)),Finset.mul_sum]
  exact sum_congr rfl fun y _ => by rw [lintegral_const_mul _ (hg y x),mul_left_comm]

theorem rate_sum {g : Y → X → ℝ → ℝ≥0∞} {p c : Y → ℝ} (hk : 0 ≤ k)
    (hp : ∀ y, 0 ≤ p y) (hc : ∀ y, 0 ≤ c y)
    (hg : ∀ y, averaged q (g y) ≤ ENNReal.ofReal (k*c y)) :
    ∑ y, ENNReal.ofReal (p y) * averaged q (g y) ≤ ENNReal.ofReal (k * ∑ y, p y*c y) := by
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
    (fun y _ => mul_nonneg hk (mul_nonneg (hp y) (hc y)))]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm k,ENNReal.ofReal_mul (hp y)]
  exact mul_le_mul' le_rfl (hg y)

#print axioms constant
#print axioms lower
#print axioms weighted
#print axioms rate_sum
end averaged
end Cuts
end Phase.Certification.Integrated
