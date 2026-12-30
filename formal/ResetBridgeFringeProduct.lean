import ResetBridgeFringePhase

/-!
# Product inequality with no division by a retained amplitude
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Fringe

variable {z u w : ℂ}

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {z u : ι → ℂ} {L : ι → ℝ}


lemma variance_nonneg {x : ℂ} (hx : ‖x‖ ≤ 1) (w : ℂ) : 0 ≤ variance x w := by
  rw [variance,sub_nonneg,← sq_abs (w*x).re]
  refine pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans ?_) 2
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hx

theorem controls_of_value {x y : ℂ} {a : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖x‖ = 1 → y = 0)
    (ha : value x y ≤ a^2) : Controls x y a := by
  intro w
  rcases hx.eq_or_lt with h | h
  · rw [hy h,mul_zero,Complex.zero_re,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (variance_nonneg hx _)
  · exact (metric_bound h y w).trans (mul_le_mul_of_nonneg_right ha (variance_nonneg hx _))

def total (z : ι → ℂ) (L : ι → ℝ) :=
  ∑ i, L i * ∏ j ∈ univ.erase i, ‖z j‖

omit [DecidableEq ι] [Fintype ι] in
lemma prod_norm_le (hz : ∀ i, ‖z i‖ ≤ 1) (s : Finset ι) : ‖∏ j ∈ s, z j‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hz i

lemma total_nonneg (z : ι → ℂ) (hl : ∀ i, 0 ≤ L i) : 0 ≤ total z L :=
  sum_nonneg fun i _ => mul_nonneg (hl i) (prod_nonneg fun _ _ => norm_nonneg _)

theorem combine (hz : ∀ i, ‖z i‖ ≤ 1) (hl : ∀ i, 0 ≤ L i)
    (h : ∀ i, Controls (z i) (u i) (L i)) :
    Controls (∏ i, z i) (productSlope z u) (total z L) := by
  intro w
  let A := variance (∏ i, z i) w
  have ha : 0 ≤ A := variance_nonneg (prod_norm_le hz _) _
  have he : |(w * productSlope z u).re| ≤ total z L * √A := by
    rw [productSlope,mul_sum,Complex.re_sum,total,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have hpos := prod_nonneg (s:=univ.erase i) (f:=fun j => ‖z j‖) (fun _ _ => norm_nonneg _)
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (hl i) hpos) (Real.sqrt_nonneg _))
    rw [sq_abs,mul_pow _ (√A),Real.sq_sqrt ha]
    have hc := times_contraction (h i) le_rfl (prod_norm_le hz (univ.erase i)) w
    rw [prod_erase_mul _ z (mem_univ i),norm_prod] at hc
    exact hc
  have hsq := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow _ (√A),Real.sq_sqrt ha] at hsq
  exact hsq

theorem readout {Ω : Type} [Fintype Ω] {E : Ω → Mat Q}
    (hz : ∀ i, ‖z i‖ ≤ 1) (hl : ∀ i, 0 ≤ L i)
    (h : ∀ i, Controls (z i) (u i) (L i))
    (he : ∀ y, (E y).PosSemidef) (ht : ∑ y, E y = 1) :
    √(oneFisher E (state (∏ i, z i)) (differential (productSlope z u))) ≤ total z L :=
  Real.sqrt_le_iff.mpr ⟨total_nonneg z hl,povm_bound (prod_norm_le hz _) (combine hz hl h) he ht⟩

end QuantumLearning.GuardedPhase.Fringe

#print axioms QuantumLearning.GuardedPhase.Fringe.combine
#print axioms QuantumLearning.GuardedPhase.Fringe.readout
