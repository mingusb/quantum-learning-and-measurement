import LearnBridgeBiasMode

/-!
# Weighted moments of original noisy proportions without clipping
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Original
open ProductTest Samples Wick.Readout
open Wick.Inverse (mix_ofReal mix_sub mix_add mix_left mix_right mix_div mix_const)
open scoped Classical
variable {X : Type} [Fintype X] {L : Law X} {k j : ℕ}
    {z : Set.Icc (0:ℝ) 1} {B : BinaryDevice} {ι : Type} [Fintype ι]
    {M G t u v w A R : ℝ} {T : Tuning M G} {P : Spectrum ι M} {n : ℤ}

variable {p : Set.Icc (0:ℝ) 1} {q : ℝ}

theorem raw_weighted (j : ℕ) (hk : 0 < k) (ht : 0 < t) (hw : 0 ≤ w)
    (h₀ : w ≤ k * B.κ * t) (h₁ : w^2 * (B.ρ+p.val) ≤ k * B.κ * t^2) :
    (shots B p k).avg (fun z => (w * |raw B z - p.val|)^j) ≤
      factorialBound j * t^j := by
  refine moment_of_exp j (fun z => mul_nonneg hw (abs_nonneg _)) ht ?_
  have hκ := B.contrast
  let y := w/(k*B.κ*t)
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : |y| ≤ 1 := by rw [abs_of_nonneg hy]; exact (div_le_one (by positivity)).mpr h₀
  have he := Real.abs_exp_sub_one_le hy'
  rw [abs_of_nonneg hy] at he
  have hf := (le_abs_self _).trans he
  have h (z : Outcomes k) :
      w * |raw B z - p.val|/t = k*B.κ*y*|raw B z - p.val| := by
    unfold y
    field_simp
  simp_rw [h]
  refine (raw_mgf B p hy hk).trans ?_
  gcongr
  have hρ := B.rho_nonneg
  have hp := p.property.1
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf (add_nonneg hρ hp)) (by positivity : 0 ≤ k*B.κ*y)) ?_
  unfold y
  field_simp
  linarith

theorem proxy_moment (h : Proxy B A q w p) (j : ℕ) (hk : 0 < k)
    (ht : 0 < t) (h₀ : 1 ≤ k*B.κ*t) (h₁ : B.ρ+q ≤ k*B.κ*t^2) :
    (shots B p k).avg (fun z => (w*|raw B z - p.val|)^j) ≤
      factorialBound j * (A*t)^j := by
  have hA : 0 < A := zero_lt_one.trans_le h.one
  refine raw_weighted j hk (by positivity) h.nonneg ?_ (h.variance.trans ?_)
  · linarith [h.weight,mul_le_mul_of_nonneg_left h₀ hA.le]
  have hκ := B.contrast
  refine (mul_le_mul_of_nonneg_left h₁ hA.le).trans ?_
  linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ h.one (by decide : (2:ℕ) ≠ 0))
    (by positivity : 0 ≤ k*B.κ*t^2)]


#print axioms raw_weighted
#print axioms proxy_moment

end Original
end Dark
end QuantumLearning.Stationary
