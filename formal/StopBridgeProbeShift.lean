import StopBridgeProbeEntangled
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open QuantumLearning.Block.Lower (traceNorm)
open QuantumLearning.Reset.Testing (Diamond.pure_norm)
namespace Probe
variable {x y : D → ℂ} {δ : ℝ}

def mass (a : ℝ) (i j : D) := if j = i then a else 0

omit [Fintype D] in
theorem mass_nonneg (ha : 0 ≤ a) (i j : D) : 0 ≤ mass a i j := by
  unfold mass;split <;> simp [ha]

theorem mass_sum (a : ℝ) (i : D) : ∑ j, mass a i j = a := by simp [mass]

theorem mass_integral (a : ℝ) (i : D) (u : D → ℂ) :
    ∑ j, (mass a i j:ℂ) * u j = a * u i := by
  simp [mass,apply_ite Complex.ofReal,ite_mul]

theorem split_half (i j : D) :
    Distribution (fun k => mass (1/2) i k + mass (1/2) j k) := by
  refine ⟨fun _ => add_nonneg (mass_nonneg (by norm_num) _ _)
    (mass_nonneg (by norm_num) _ _),?_⟩
  rw [sum_add_distrib,mass_sum,mass_sum];norm_num

theorem separation (hz : ‖z‖ = 1) :
    1 - ‖(1/2:ℂ) * z + (1/2:ℂ) * 1‖^2 = (‖z-1‖/2)^2 := by
  rw [← mul_add,norm_mul,norm_div,norm_one,Complex.norm_ofNat,div_pow,mul_pow,
    ← Complex.normSq_eq_norm_sq (z+1),← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub,Complex.normSq_add,Complex.normSq_one,Complex.normSq_eq_norm_sq,hz]
  ring

theorem shift_diamond (hd : 2 ≤ Fintype.card D) (i : D) (hz : ‖z‖ = 1) :
    ‖z-1‖/2 ≤ echoHalfDiamond (choiOp (gate (shift i) z)) (choiOp 1) := by
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hd i
  apply bound (split_half i j) (fun k => z ^ shift i k) (fun _ => by simp [norm_pow,hz])
  simp only [Complex.ofReal_add,add_mul,sum_add_distrib,mass_integral]
  simpa only [shift,ite_true,ite_eq_right hj,pow_one,pow_zero,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using separation hz

#print axioms split_half
#print axioms separation
#print axioms shift_diamond
end Probe
end Phase.Certification.Integrated
