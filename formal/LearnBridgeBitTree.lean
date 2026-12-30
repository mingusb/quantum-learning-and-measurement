import LearnBridgeCoeffSignal

/-!
# A finite one-bit decision tree on unnormalised environment vectors
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}

def report (imag : Bool) : ℂ →L[ℝ] ℝ := if imag then Complex.imCLM else Complex.reCLM

theorem abs_report (imag : Bool) (z : ℂ) : |report imag z| ≤ ‖z‖ := by
  cases imag
  · exact Complex.abs_re_le_norm _
  exact Complex.abs_im_le_norm _

def coin (imag : Bool) (z : ℂ) : ℝ := (1 + report imag z)/2

theorem coin_bounds (imag : Bool) {z : ℂ} (hz : ‖z‖ = 1) :
    coin imag z ∈ Set.Icc (0:ℝ) 1 := by
  have h := abs_le.mp ((abs_report imag z).trans_eq hz)
  unfold coin
  constructor <;> linarith

/-- Each branch has a factor of one quarter for the preparation and sign coins.
The support of the second component encodes the Y measurement, when performed. -/
def bitMass (imag : Bool) (x : ℝ) : List (Pulse E R) → ℂ → E → ℝ
  | [], z, e => coin imag z * ‖e‖^2
  | p::ps, z, e => (∑ o : Out, bitMass imag x ps (z * record p.side o) (result p.u x o e))/4

theorem mass_bounds (imag : Bool) (ps : List (Pulse E R)) {z : ℂ} (hz : ‖z‖ = 1)
    (e : E) (hx : |x| ≤ 1) : bitMass imag x ps z e ∈ Set.Icc (0:ℝ) (‖e‖^2) := by
  induction ps generalizing z e with
  | nil =>
    rw [bitMass]
    have h := coin_bounds imag hz
    exact ⟨mul_nonneg h.1 (sq_nonneg _), mul_le_of_le_one_left (sq_nonneg _) h.2⟩
  | cons p ps ih =>
    have hh (o : Out) := ih (z := z * record p.side o)
      (by rw [norm_mul, hz, record_norm, one_mul]) (result p.u x o e)
    rw [bitMass]
    constructor
    · exact div_nonneg (sum_nonneg fun i _ => (hh i).1) (by norm_num)
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    exact (sum_le_sum fun i _ => (hh i).2).trans_eq
      ((branch_mass p.isometry hx e).trans (mul_comm _ _))

def probability (ps : List (Pulse E R)) (e : E) (imag : Bool) (x : ℝ) :=
  bitMass imag x ps 1 e

theorem probability_bounds (ps : List (Pulse E R)) {e : E} (he : ‖e‖ = 1)
    (imag : Bool) (hx : |x| ≤ 1) : probability ps e imag x ∈ Set.Icc (0:ℝ) 1 := by
  simpa only [probability, he, one_pow] using mass_bounds imag ps norm_one e hx

#print axioms mass_bounds
#print axioms probability_bounds

end QuantumLearning.Control.Probe
