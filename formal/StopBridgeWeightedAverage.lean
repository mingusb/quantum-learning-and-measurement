import StopBridgeTreeEnergy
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
variable {L : I → Type} [∀ i, Fintype (L i)]
  {Y' : I → Type} [∀ i, Fintype (Y' i)]
  {R' : ∀ i, Matrix (L i) B ℂ}
variable {F : Flow D B Y} {S' : ℝ} {fresh : Bool} {cap : ℕ}
open Average
variable {f₀ : Y → ℂ} {g₀ : X → Y → ℂ → ℂ} {α K : ℝ}

def averaged (q : X → ℝ) (G : X → ℝ → ℝ≥0∞) :=
  ∑ x, ENNReal.ofReal (q x) * ∫⁻ t in Set.Icc (3:ℝ) 4, G x t

def relative (f : Y → ℂ) (g : X → Y → ℂ → ℂ) (α : ℝ) (x : X) (t : ℝ) :=
  divergence (squareLaw f) (altLaw g x (circle (α*t)))

theorem of_discrete [MeasurableSpace X] [MeasurableSingletonClass X]
    (q : X → ℝ) (g : X → ℝ≥0∞) :
    ∫⁻ x, g x ∂(Measure.sum (fun x => ENNReal.ofReal (q x) • Measure.dirac x)) =
      ∑ x, ENNReal.ofReal (q x) * g x := by
  rw [lintegral_sum_measure,tsum_fintype]
  exact sum_congr rfl fun _ _ => by rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]

theorem weighted_average (hq : ∀ x, 0 ≤ q x) (hk : 0 ≤ K) (ha : 0 < α)
    (hg : ∀ x y, Differentiable ℂ (g₀ x y)) (hn : ∀ x y, g₀ x y 1 = f₀ y)
    (hb : ∀ z, ‖z‖ = 1 → ∑ x, q x * distance f₀ g₀ x z ≤ K * ‖z-1‖^2) :
    averaged q (relative f₀ g₀ α) ≤ ENNReal.ofReal (1800*K*α^2) := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  let μ := Measure.sum (fun x => ENNReal.ofReal (q x) • Measure.dirac x)
  have hs : IsFiniteMeasure μ := by
    constructor
    simp only [μ,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,
      _root_.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.sum_lt_top.mpr fun x _ => ENNReal.ofReal_lt_top
  have hh : Assumptions μ f₀ g₀ K := by
    refine ⟨hk,hg,fun _ _ => measurable_of_finite _,hn,?_⟩
    intro z hz
    rw [of_discrete]
    have hp (x : X) : 0 ≤ distance f₀ g₀ x z :=
      sum_nonneg (fun _ _ => sq_nonneg _)
    have hu := ENNReal.ofReal_le_ofReal (hb z hz)
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hq x) (hp x))] at hu
    refine le_trans (le_of_eq ?_) hu
    exact sum_congr rfl fun x _ => (ENNReal.ofReal_mul (hq x)).symm
  have hp := hh.phase_average ha
  rw [of_discrete] at hp
  exact hp

#print axioms of_discrete
#print axioms weighted_average
end Cuts
end Phase.Certification.Integrated
