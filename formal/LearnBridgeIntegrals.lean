import LearnBridgeGaussian
import BlockChart

/-!
# Integrability of the collective readout and its directional statistics

The block density is a tensor power of a positive Gram matrix.
A Gaussian majorant remains after tilting by any effect, with tilt
parameter at most one quarter.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] {l t : ℕ}

def raw (t : ℕ) (x : Grid D l) := copies t (gram x)
def raised (t : ℕ) (E : Mat D) (s : ℝ) (x : Grid D l) :=
  Real.exp (s * mass E (gram x)) • raw t x

omit [Fintype D] [DecidableEq D] in
theorem continuous_raw (t : ℕ) : Continuous (raw t : Grid D l → Mat (Fin t → D)) :=
  (continuous_copies t).comp continuous_gram

theorem continuous_raised (t : ℕ) (E : Mat D) (s : ℝ) :
    Continuous (raised t E s : Grid D l → Mat (Fin t → D)) :=
  (continuous_const.mul ((Lower.pairL E).continuous.comp continuous_gram)).rexp.smul
    (continuous_raw t)

theorem raw_pos (t : ℕ) (x : Grid D l) : 0 ≤ raw t x :=
  copies_nonneg t (gram_nonneg x)

theorem radial_bound {a : ℝ} (ha : 0 ≤ a) (t : ℕ) {y : ℝ} (hy : y ≤ a / 4) :
    Real.exp (-a) * (Real.exp y * a ^ t) ≤
      Real.exp (-(1 / 2) * a) * ((4 : ℝ) ^ t * t.factorial) := by
  have h := Real.pow_div_factorial_le_exp (a / 4) (show 0 ≤ a / 4 by positivity) t
  rw [div_pow, div_div] at h
  have hh : a ^ t ≤ Real.exp (a / 4) * ((4 : ℝ) ^ t * t.factorial) := by
    exact (div_le_iff₀ (by positivity)).mp h
  calc
    _ ≤ Real.exp (-a) * (Real.exp y * (Real.exp (a / 4) * ((4 : ℝ) ^ t * t.factorial))) := by
      gcongr
    _ = Real.exp (-a + y + a / 4) * ((4 : ℝ) ^ t * t.factorial) := by
      rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by gcongr; linarith

theorem raised_integrable (t : ℕ) {E : Mat D} (he : 0 ≤ E) (hu : E ≤ 1)
    {s : ℝ} (hs : s ≤ 1 / 4) : Integrable (raised t E s) (ginibre D l) := by
  rw [ginibre, integrable_tilted_iff (f := fun x : Grid D l => -‖x‖ ^ 2) radial_unit]
  refine ((radial (D := D) (l := l) (a := 1 / 2) (by norm_num)).mul_const
    ((4 : ℝ) ^ t * t.factorial)).mono' ?_ (ae_of_all _ ?_)
  · exact ((continuous_norm.pow 2).neg.rexp.smul
      (continuous_raised t E s)).aestronglyMeasurable
  intro x
  have hm : mass E (gram x) ≤ ‖x‖ ^ 2 := by
    apply (trace_mono (gram_nonneg x) hu).trans
    rw [one_mul, gram_trace, ← Complex.ofReal_pow, Complex.ofReal_re]
  have h : s * mass E (gram x) ≤ ‖x‖ ^ 2 / 4 :=
    (mul_le_mul hs hm (mass_nonneg he (gram_nonneg x)) (by norm_num)).trans_eq (by ring)
  simp only [raised, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply le_trans _ (radial_bound (sq_nonneg ‖x‖) t h)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (gram_copies_norm x t) (Real.exp_pos _).le) (Real.exp_pos _).le

theorem raw_integrable (t : ℕ) : Integrable (raw t) (ginibre D l) := by
  have he : raised t (0 : Mat D) 0 = (raw t : Grid D l → _) := by
    funext x
    simp [raised]
  simpa only [he] using
    raised_integrable (D := D) (l := l) t (E := 0) le_rfl zero_le_one (s := 0) (by norm_num)

def gramMean (D : Type*) [Fintype D] [DecidableEq D] (t l : ℕ) : Mat (Fin t → D) :=
  ∫ x : Grid D l, raw t x ∂ginibre D l

theorem gramMean_pos (D : Type*) [Fintype D] [DecidableEq D] (t l : ℕ) :
    0 ≤ gramMean D t l := integral_nonneg (raw_pos t)

#print axioms raised_integrable
#print axioms raw_integrable
#print axioms gramMean_pos

end QuantumLearning.Block.Learn
