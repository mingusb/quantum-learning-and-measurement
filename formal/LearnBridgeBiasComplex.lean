import LearnBridgeBiasRaw

/-!
# Variance of real and imaginary signed contrasts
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

theorem mix_read (L : Law X) (f : X → Spoke → ℝ) :
    L.mix (fun x => readComplex (f x)) = readComplex (fun i => L.avg (fun x => f x i)) := by
  simp only [readComplex,mix_add,mix_right,mix_ofReal,Law.sub]

theorem read_square (f : Spoke → ℝ) :
    ‖readComplex f‖^2 ≤ 4 * ∑ i, (f i)^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (read_bound f) 2).trans ?_
  simpa [Spoke] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Spoke => (1:ℝ)) (fun i => |f i|)

theorem read_variance (f : X → Spoke → ℝ) (g : Spoke → ℝ)
    (h : ∀ i, L.avg (fun x => (f x i-g i)^2) ≤ v) :
    L.avg (fun x => ‖readComplex (f x) - readComplex g‖^2) ≤ 16*v := by
  simp_rw [read_sub]
  refine (L.mono (fun x => read_square (fun i => f x i - g i))).trans ?_
  rw [Law.left,Law.sum_avg]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  simp [Spoke]
  ring

def contrast (B : BinaryDevice) (e : Bool) (a b : Channel ι) (o : Bool)
    (y : Data ι k) := Tuning.parityValue (fun z => raw B (y (e,z))) a b o

theorem contrast_mean (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (hk : 0 < k) (e : Bool) (a b : Channel ι) (o : Bool) :
    (observe B T P n k).mix (contrast B e a b o) = T.parity P (signed n e) a b o := by
  unfold contrast Tuning.parityValue
  rw [mix_read,← T.parity_exact]
  simp_rw [menu_mean B T P n hk]
  rfl

theorem contrast_second (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (hk : 0 < k) (e : Bool) (a b : Channel ι) (o : Bool)
    (h : ∀ i : Spoke, B.ρ + (ideal T P n (e,a,b,o,i)).val ≤ v) :
    (observe B T P n k).avg (fun y => ‖contrast B e a b o y - T.parity P (signed n e) a b o‖^2) ≤
      16*v/(k*B.κ) := by
  have := B.contrast
  rw [mul_div_assoc,← T.parity_exact]
  exact read_variance (L := observe B T P n k) (v := v/(k*B.κ))
    (fun y i => raw B (y (e,a,b,o,i))) (fun i => (ideal T P n (e,a,b,o,i)).val)
    fun i => (menu_second B T P n hk (e,a,b,o,i)).trans
    (div_le_div_of_nonneg_right (h i) (by positivity))

#print axioms contrast_mean
#print axioms contrast_second

end Original
end Dark
end QuantumLearning.Stationary
