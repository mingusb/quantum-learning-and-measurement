import StopBridgeForwardArray
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

variable {Ω : Y → Type} [∀ y, Fintype (Ω y)]

theorem word_record (c : (y : Y) → Ω y → ℂ) (e : (y : Y) → X → Ω y → ℕ)
    (ha : ∀ y, ∑ s, c y s = a₀ y)
    (hb : ∀ x y, b₀ x y = arcValue (c y) (e y) x)
    (he : ∀ y s, ∑ x, e y x s = h * N y)
    (hn : ∑ y, ‖a₀ y‖^2 = 1)
    (hs : ∀ x z, ‖z‖ = 1 → ∑ y, ‖b₀ x y z‖^2 = 1) :
    PolynomialRecord a₀ b₀ N h := by
  refine ⟨hn,hs,?_,?_,?_⟩
  · intro x y
    simp only [hb,arcValue,one_pow,mul_one,ha]
  · intro x y z _
    rw [hb]
    unfold arcValue
    fun_prop
  intro y
  simp only [hb,(arc_derivative ..).deriv,one_pow,mul_one]
  rw [sum_comm]
  simp only [← Finset.mul_sum,← Nat.cast_sum,he,Nat.cast_mul,← Finset.sum_mul,ha]
  ring

omit [Fintype D] [DecidableEq D] in
theorem path_record (c : (y : Y) → Ω y → ℂ)
    (path : (y : Y) → Ω y → Fin (N y) → D)
    (ha : ∀ y, ∑ s, c y s = a₀ y)
    (hb : ∀ x y z, b₀ x y z = ∑ s, c y s * z ^ (∑ i, A x (path y s i)))
    (he : Balanced A h) (hn : ∑ y, ‖a₀ y‖^2 = 1)
    (hs : ∀ x z, ‖z‖ = 1 → ∑ y, ‖b₀ x y z‖^2 = 1) :
    PolynomialRecord a₀ b₀ N h := by
  apply word_record c (fun y x s => ∑ i, A x (path y s i))
    ha (fun x y => funext (hb x y)) _ hn hs
  intro y s
  rw [sum_comm]
  simp only [he _,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm (N y)]

#print axioms word_record
#print axioms path_record
end Phase.Certification.Integrated
