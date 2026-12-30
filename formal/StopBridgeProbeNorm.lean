import StopBridgeProbeProjection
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

theorem dual_abs {M : Mat D} (hM : Mᴴ = M) (hd : 0 < δ)
    (hc : M * M * M = δ^2 • M) :
    CFC.abs M = δ⁻¹ • (M * M) := by
  apply CFC.sqrt_unique
  · rw [Matrix.star_eq_conjTranspose,hM,Matrix.smul_mul,Matrix.mul_smul,
      ← Matrix.mul_assoc,hc,Matrix.smul_mul,smul_smul,smul_smul,
      show δ⁻¹ * δ⁻¹ * δ^2 = 1 by field_simp,one_smul]
  have hm := posSemidef_conjTranspose_mul_self M
  rw [hM] at hm
  exact (hm.smul (inv_nonneg.mpr hd.le)).nonneg

theorem distance_norm (hx : unit x) (hy : unit y) (hd : 0 < δ)
    (hc : 1 - ‖star x ⬝ᵥ y‖^2 = δ^2) :
    traceNorm (ket x - ket y) / 2 = δ := by
  have hh : (ket x - ket y)ᴴ = ket x - ket y := by
    rw [conjTranspose_sub,adjoint,adjoint]
  have h := distance_cube hx hy
  rw [hc] at h
  rw [traceNorm,dual_abs hh hd h,trace_smul,distance_trace hx hy,hc,Complex.smul_re,
    smul_eq_mul,Complex.ofReal_re]
  field_simp

theorem distance_lower (hx : unit x) (hy : unit y)
    (hc : 1 - ‖star x ⬝ᵥ y‖^2 = δ^2) :
    δ ≤ traceNorm (ket x - ket y) / 2 := by
  rcases le_or_gt δ 0 with hd | hd
  · exact hd.trans (div_nonneg (QuantumLearning.Block.Lower.traceNorm_nonneg _) (by norm_num))
  exact (distance_norm hx hy hd hc).symm.le

#print axioms dual_abs
#print axioms distance_norm
#print axioms distance_lower
end Probe
end Phase.Certification.Integrated
