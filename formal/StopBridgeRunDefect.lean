import StopBridgeAdaptiveEntropy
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
namespace Run
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open QuantumLearning.ProductTest.Law (wedge)
variable {b' : X → ℝ}

def alternative (L : Run D Y) (v : X → Col D) (z : ℂ) (x : X) :=
  L.output (choiOp (turn (v x) z))

def before (q : X → ℝ) (a : ℝ) (b : X → ℝ) := ∑ x, q x * wedge a (b x)

def after (L : Run D Y) (q : X → ℝ) (v : X → Col D) (z : ℂ)
    (a : ℝ) (b : X → ℝ) :=
  ∑ x, q x * ∑ y, wedge (a * L.target y) (b x * L.alternative v z x y)

omit [Fintype X] in
theorem Valid.alternative (h : Valid L) (hv : ∀ x, weight (v x) = 1) (hz : ‖z‖ = 1) (x : X) :
    Law (L.alternative v z x) :=
  h.law _ (unitary_channel _ (unitary (hv x) hz))

theorem Valid.join (h : Valid L) (hv : TwoDesign q v) (hz : ‖z‖ = 1) (ha : 0 ≤ a)
    (hb : ∀ x, 0 ≤ b' x) :
    L.after q v z a b' ≤ before q a b' +
      a * ∑ x, q x * hell L.target (L.alternative v z x) := by
  rw [before,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hh := Cuts.join h.target (h.alternative hv.unit hz x) ha (hb x)
  exact (mul_le_mul_of_nonneg_left hh (hv.nonneg x)).trans_eq (by ring)

theorem defect_start [Nonempty D] (hf : Tree D cap true S F) {u : Col B}
    (hu : weight u = 1) (hv : TwoDesign q v) (hz : ‖z‖ = 1) (ha : 0 ≤ a)
    (hb : ∀ x, 0 ≤ b' x) :
    (start F u).after q v z a b' ≤ before q a b' +
      a * (blockRate D S * (start F u).cost * ‖z-1‖^2) := by
  refine ((valid_start hf hu).join hv hz ha hb).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ha)
  simp only [target,alternative,cost,start,hf.toll_eq,hf.valid.pure]
  exact hf.hell_bound hv hz u

omit [Fintype D] in
theorem before_sum (L : Run D Y) (q : X → ℝ) (v : X → Col D) (z : ℂ) (a : ℝ) (b : X → ℝ) :
    (∑ y, before q (a * L.target y) (fun x => b x * L.alternative v z x y)) =
      L.after q v z a b := by
  unfold before after
  rw [sum_comm]
  simp only [Finset.mul_sum]

#print axioms Valid.join
#print axioms defect_start
#print axioms before_sum
end Run
end Cuts
end Phase.Certification.Integrated
