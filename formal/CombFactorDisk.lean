import CombFactorAlgebra
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Basic

/-!
# Regularity of the synthesized isometries

The input to this part of the proof is a square matrix polynomial for
each prefix. We exhibit a common denominator for every entry of each
turn, including the case when the inverse factor is nonconstant.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Polynomial Filter
open scoped Matrix Kronecker Topology

variable {A B D H I R : Type}

/-- Matrix polynomial evaluated entry by entry. -/
def value (P : Matrix I R ℂ[X]) (z : ℂ) : Matrix I R ℂ :=
  P.map (eval z)

theorem value_apply (P : Matrix I R ℂ[X]) (z : ℂ) (i : I) (r : R) :
    value P z i r = (P i r).eval z := rfl

theorem value_one [DecidableEq H] (z : ℂ) :
    value (1 : Matrix H H ℂ[X]) z = 1 := by
  ext i j
  simp [value_apply, Matrix.one_apply, apply_ite (eval z)]

theorem det_value [Fintype H] [DecidableEq H] (P : Matrix H H ℂ[X]) (z : ℂ) :
    (value P z).det = P.det.eval z := ((evalRingHom z).map_det P).symm

theorem adjugate_value [Fintype H] [DecidableEq H] (P : Matrix H H ℂ[X]) (z : ℂ) :
    (value P z).adjugate = value P.adjugate z :=
  ((evalRingHom z).map_adjugate P).symm

/-- A rational transfer entry with no poles on the closed unit disk. -/
def DiskRational (f : ℂ → ℂ) : Prop :=
  ∃ p q : ℂ[X], (∀ z : ℂ, ‖z‖ ≤ 1 → q.eval z ≠ 0) ∧
    ∀ z : ℂ, f z = p.eval z / q.eval z

theorem eval_analytic (p : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w => p.eval w) z :=
  (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p) z (Set.mem_univ _)

theorem DiskRational.analytic {f : ℂ → ℂ} (hf : DiskRational f)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ f z := by
  obtain ⟨p, q, hq, h⟩ := hf
  rw [funext h]
  exact (eval_analytic p z).div (eval_analytic q z) (hq z hz)

/-- The no-zero condition on a supplied spectral factor. -/
def Outer [Fintype H] [DecidableEq H] (P : Matrix H H ℂ[X]) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 → P.det.eval z ≠ 0

theorem Outer.unit [Fintype H] [DecidableEq H] {P : Matrix H H ℂ[X]} (hp : Outer P)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : IsUnit (value P z).det := by
  rw [det_value, isUnit_iff_ne_zero]
  exact hp z hz

theorem Outer.near [Fintype H] [DecidableEq H] {P : Matrix H H ℂ[X]} (hp : Outer P)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ∀ᶠ w in 𝓝 z, IsUnit (value P w).det := by
  filter_upwards [(eval_analytic P.det z).continuousAt.eventually_ne (hp z hz)] with w hw
  rw [det_value, isUnit_iff_ne_zero]
  exact hw

theorem turn_apply [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
    (W : Matrix H H ℂ) (V : Matrix (B × A × H) D ℂ) (b : B) (d : D) (a : A) (r : H) :
    turn W V (b, d) (a, r) = ∑ h, W⁻¹ r h * V (b, a, h) d := by
  simp only [turn, transpose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    carry, kronecker_apply, Matrix.one_apply, regroup, of_apply]
  simp

/-- The denominator is the previous determinant. The numerator is a
contraction of its adjugate with the current polynomial factor. -/
theorem turn_rational [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
    (P : Matrix H H ℂ[X]) (Q : Matrix (B × A × H) D ℂ[X]) (hp : Outer P)
    (i : B × D) (j : A × H) :
    DiskRational (fun z => turn (value P z) (value Q z) i j) := by
  obtain ⟨b, d⟩ := i
  obtain ⟨a, r⟩ := j
  refine ⟨∑ h, P.adjugate r h * Q (b, a, h) d, P.det, hp, fun z => ?_⟩
  dsimp only
  rw [turn_apply, Matrix.inv_def, det_value, Ring.inverse_eq_inv, adjugate_value,
    eval_finsetSum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  rw [Matrix.smul_apply, smul_eq_mul, value_apply, value_apply, eval_mul]
  ac_rfl

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.DiskRational.analytic
#print axioms QuantumLearning.CombFactor.turn_rational

