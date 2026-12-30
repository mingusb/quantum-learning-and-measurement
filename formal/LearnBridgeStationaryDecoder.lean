import LearnBridgeStationarySettings

/-!
# A deterministic frequency estimator and the stability needed for mode fitting
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Readout
open scoped Classical
variable {G : ℝ}

namespace Tuning
variable (T : Tuning M G) (P Q : Spectrum ι M) (n : ℤ) (a b : Channel ι) {d : ℝ}

def estimatePair (f : Station ι → ℝ) (a b : Channel ι) :=
  Inverse.estimate (parityValue f a b false) (parityValue f a b true) / (T.amp : ℂ)^2

def estimate (f : Station ι → ℝ) (i j : ι) :=
  Spectrum.combine (fun x y => T.estimatePair f (i,x) (j,y))

theorem weak :
    Inverse.Small ((modulation n a).common (modulation n b) P (T.pair a b).strength)
      ((T.amp : ℂ)^2 * P.mixed n a b) := by
  rw [← T.dot_eq]
  exact (modulation n a).weak (modulation n b) P _
    (T.shift_small P n a (T.left a b)) (T.shift_small P n b (T.right a b))

theorem even :
    T.parity P n a b false =
      Inverse.even ((modulation n a).common (modulation n b) P (T.pair a b).strength)
        ((T.amp : ℂ)^2 * P.mixed n a b) := by
  rw [parity,Path.even_formula,T.dot_eq]
  rfl

theorem odd :
    T.parity P n a b true =
      Inverse.odd ((modulation n a).common (modulation n b) P (T.pair a b).strength)
        ((T.amp : ℂ)^2 * P.mixed n a b) := by
  rw [parity,Path.odd_formula,T.dot_eq]
  rfl

theorem pair_exact : T.estimatePair (T.chances P n) a b = P.mixed n a b := by
  rw [estimatePair,T.parity_exact,T.parity_exact,T.even,T.odd,(T.weak P n a b).exact]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr T.positive.ne'))

theorem mode_exact (i j : ι) : T.estimate (T.chances P n) i j = P.mode i j n := by
  simp only [estimate,T.pair_exact,P.mode_parts]

theorem pair_error (f : Station ι → ℝ) :
    ‖T.estimatePair f a b - P.mixed n a b‖ ≤ (8/T.amp^2) *
      (‖parityValue f a b true - T.parity P n a b true‖ + ‖T.parity P n a b true‖ *
        ‖parityValue f a b false - T.parity P n a b false‖) := by
  have ht := (T.weak P n a b).stable (parityValue f a b false) (parityValue f a b true)
  rw [estimatePair,div_sub' (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr T.positive.ne')),
    norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg T.positive.le,T.odd,T.even]
  refine (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans_eq ?_
  ring

theorem pair_diff (h : ∀ z, |T.chances P n z - T.chances Q n z| ≤ d) :
    ‖P.mixed n a b - Q.mixed n a b‖ ≤ (64/T.amp^2) * d := by
  have hs : ‖T.parity Q n a b true‖ ≤ 1 := by
    rw [T.odd]
    exact (T.weak Q n a b).odd_bound.trans (by norm_num)
  rw [← T.pair_exact P]
  refine (T.pair_error Q n a b _).trans ?_
  rw [T.parity_exact,T.parity_exact]
  have he := (mul_le_of_le_one_left (norm_nonneg _) hs).trans (T.parity_diff P Q n a b h false)
  exact (mul_le_mul_of_nonneg_left (add_le_add (T.parity_diff P Q n a b h true) he)
    (by positivity : (0:ℝ) ≤ 8/T.amp^2)).trans_eq (by ring)

theorem mode_diff (h : ∀ z, |T.chances P n z - T.chances Q n z| ≤ d) (i j : ι) :
    ‖P.mode i j n - Q.mode i j n‖ ≤ (256/T.amp^2) * d := by
  rw [P.mode_parts,Q.mode_parts,Spectrum.combine_sub]
  refine (Spectrum.combine_bound _).trans ((sum_le_sum fun _ _ =>
    sum_le_sum fun _ _ => T.pair_diff P Q n _ _ h).trans_eq ?_)
  simp only [Fintype.sum_bool]
  ring

#print axioms mode_exact
#print axioms pair_error
#print axioms mode_diff

end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
