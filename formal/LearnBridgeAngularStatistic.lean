import LearnBridgeSphere
import LearnBridgeReadout

/-!
# One block of the unit-direction estimator

The reported matrix is t times the estimator. Its scalar exponential
is dominated by the exact angular transform at both signs.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  {i t : ℕ} {s : ℝ} {Q ρ : Mat D} {v : Vec D}

def angularReport (t i : ℕ) (u : CircleGrid D i) :=
  corrected i ((↑(area D i + t : ℕ) : ℝ) • gram u.val)

def angularWeight (t i : ℕ) (ρ : Mat D) (u : CircleGrid D i) : ℝ :=
  mass (directionDensity t i u) (copies t ρ)

def angularFactor (t i : ℕ) (Q : Mat D) (s : ℝ) (u : CircleGrid D i) :=
  (1 - s * mass Q (gram u.val))⁻¹ ^ (area D i + t)

def angularScore (t i : ℕ) (Q ρ : Mat D) (u : CircleGrid D i) :=
  mass Q (angularReport t i u) - t * mass Q ρ

omit [Nonempty D] in
theorem angularReport_self (t i : ℕ) (u : CircleGrid D i) :
    IsSelfAdjoint (angularReport t i u) :=
  corrected_self _ (smul_nonneg (by positivity) (gram_nonneg _))

theorem angularWeight_nonneg (t i : ℕ) (hρ : Mixed ρ) (u : CircleGrid D i) :
    0 ≤ angularWeight t i ρ u :=
  mass_nonneg (directionDensity_nonneg _ _ _) (copies_mixed hρ _).1

omit [Nonempty D] in
theorem angularScore_formula (t i : ℕ) (ht : Matrix.trace Q = 1) (u : CircleGrid D i) :
    angularScore t i Q ρ u =
      (↑(area D i + t : ℕ) : ℝ) * mass Q (gram u.val) - ↑(i+1:ℕ) - t * mass Q ρ := by
  rw [angularScore, angularReport, corrected_mass i _ ht, mass_comm, mass_smul, mass_comm]

omit [Nonempty D] in
theorem directionDensity_continuous (D : Type*) [Fintype D] [DecidableEq D] (t i : ℕ) :
    Continuous (directionDensity (D := D) t i) :=
  by
    have h : Continuous (fun u : CircleGrid D i => raw t u.val) :=
      (continuous_raw t).comp continuous_subtypeVal
    let A := normalize D t i
    exact (((continuous_const (y := A)).mul h).mul
      (continuous_const (y := star A))).const_smul (coefficient (area D i) t)

omit [Nonempty D] in
theorem angularReport_continuous (D : Type*) [Fintype D] [DecidableEq D] (t i : ℕ) :
    Continuous (angularReport (D := D) t i) :=
  by
    have h : Continuous (fun u : CircleGrid D i => gram u.val) :=
      continuous_gram.comp continuous_subtypeVal
    exact (h.const_smul (↑(area D i+t:ℕ):ℝ)).sub
      (continuous_const (y := (↑(i+1:ℕ):ℝ) • (1: Mat D)))

omit [Nonempty D] in
theorem angularWeight_continuous (t i : ℕ) (ρ : Mat D) : Continuous (angularWeight t i ρ) := by
  unfold angularWeight
  simp_rw [mass_comm _ (copies t ρ)]
  exact (Lower.pairL _).continuous.comp (directionDensity_continuous D t i)

omit [Nonempty D] in
theorem angularScore_continuous (t i : ℕ) (Q ρ : Mat D) : Continuous (angularScore t i Q ρ) :=
  ((Lower.pairL Q).continuous.comp (angularReport_continuous D t i)).sub continuous_const

omit [Nonempty D] in
theorem angularFactor_continuous (t i : ℕ) (hq : IsStarProjection Q) (hs : s ≤ 1/4) :
    Continuous (angularFactor t i Q s) := by
  have h : Continuous fun u : CircleGrid D i => mass Q (gram u.val) :=
    (Lower.pairL Q).continuous.comp (continuous_gram.comp continuous_subtypeVal)
  exact ((continuous_const.sub (continuous_const.mul h)).inv₀
    (fun u => (positive_shift hq hs u).ne')).pow _

theorem compact_int {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [CompactSpace E] [NormedAddCommGroup F]
    {μ : Measure E} [IsFiniteMeasure μ] {f : E → F} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem gamma_jensen {x : ℝ} (hx : 0 < 1 - x) (b : ℕ) :
    Real.exp (b * x) ≤ (1 - x)⁻¹ ^ b := by
  rw [Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [le_inv_comm₀ (Real.exp_pos _) hx, ← Real.exp_neg]
  linarith [Real.add_one_le_exp (-x)]

omit [Nonempty D] in
theorem angular_jensen (t i : ℕ) (hq : IsStarProjection Q) (htr : Matrix.trace Q = 1)
    (hs : s ≤ 1/4) (u : CircleGrid D i) :
    Real.exp (s * angularScore t i Q ρ u) ≤
    Real.exp (-s * ↑(i+1:ℕ)) * Real.exp (-s * t * mass Q ρ) * angularFactor t i Q s u := by
  have he : s * angularScore t i Q ρ u =
      -s * ↑(i+1:ℕ) + -s * t * mass Q ρ + ↑(area D i+t:ℕ) * (s * mass Q (gram u.val)) := by
    rw [angularScore_formula t i htr]
    ring
  rw [he, Real.exp_add, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (gamma_jensen (positive_shift hq hs u) _) (by positivity)

#print axioms angularScore_formula
#print axioms angular_jensen

end QuantumLearning.Block.Learn
