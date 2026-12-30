import LearnBridgeDirectAtom

/-!
# Signed constant control, its complex coherence and its binary output
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info.Direct
open scoped Classical
open Lines Bands Spectrum Wick
open Wick.Readout

variable {ι : Type} [Fintype ι] {M s g G a b : ℝ}

variable (i : ι) (hg : 0 < g) (hG : g ≤ G)

def dcBudget : Budget ι G where
  strength j := if j = i then g else 0
  nonneg j := by split; exacts [hg.le,le_rfl]
  total := by simpa using hG

def dcPath := Tuning.modulation 0 (i,false)

def dcProbe := (dcBudget i hg hG).pilot (dcPath i)

theorem dc_controls (t : ℝ) :
    (dcProbe i hg hG).strength i = g ∧
    ((dcProbe i hg hG).profile false).atLabel i t = 1 ∧
    ((dcProbe i hg hG).profile true).atLabel i t = -1 := by
  simp [dcProbe,dcBudget,Budget.pilot,Path.flip,Path.rev,dcPath,Tuning.modulation,realTone_cos]

theorem dc_shift (P : Spectrum ι M) :
    (dcPath i).shift P (dcBudget i hg hG).strength =
      (g : ℂ) • P.component 0 (i,false) := by
  have he (t : ℝ) : (dcPath i).signal P (dcBudget i hg hG).strength t =
      (g : ℂ) • (realTone 0 false t : ℂ) • P.field i t := by
    rw [Path.signal,sum_eq_single i]
    · simp [dcPath,Tuning.modulation,dcBudget,mul_smul]
    · intro j _ hj
      simp [dcBudget,hj]
    simp
  simp only [Path.shift,he,integral_smul,Spectrum.component]

variable (h : admissible M s (0,b))

theorem dc_shift_sq :
    ‖(dcPath i).shift (spike i h) (dcBudget i hg hG).strength‖^2 = g^2*b := by
  rw [dc_shift,norm_smul,Complex.norm_real,Real.norm_of_nonneg hg.le,mul_pow,dc_energy]

def dcCoherence (g b : ℝ) := Real.exp (-2*g^2*b)

theorem dc_visibility :
    ((dcProbe i hg hG).profile false).visibility ((dcProbe i hg hG).profile true)
      (spike i h) (dcProbe i hg hG).strength = (dcCoherence g b : ℂ) := by
  change ((dcPath i).flip false).visibility ((dcPath i).flip true) (spike i h)
    (dcBudget i hg hG).strength = _
  rw [Path.visibility_flip,Path.common_self,← Complex.exp_add,Path.diag_dot,
    dc_shift_sq i hg hG h,dcCoherence,Complex.ofReal_exp]
  simp only [Path.polarity,Bool.false_eq_true,↓reduceIte]
  push_cast
  congr 1
  ring

theorem dc_probability :
    (dcProbe i hg hG).probability (spike i h) = (1 - dcCoherence g b)/2 := by
  rw [dcProbe,Budget.pilot_law,Path.oddMass,dc_shift_sq i hg hG h,dcCoherence,mul_assoc]

theorem dc_derivative (g b : ℝ) :
    HasDerivAt (dcCoherence g) (dcCoherence g b * (-2*g^2)) b := by
  unfold dcCoherence
  simpa only [mul_one] using ((hasDerivAt_id' b).const_mul (-2*g^2)).exp

theorem dc_derivative_neg (hg : 0 < g) (b : ℝ) :
    deriv (dcCoherence g) b < 0 := by
  rw [(dc_derivative g b).deriv]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (mul_neg_of_neg_of_pos (by norm_num) (by positivity))

#print axioms dc_controls
#print axioms dc_shift
#print axioms dc_shift_sq
#print axioms dc_visibility
#print axioms dc_probability
#print axioms dc_derivative
#print axioms dc_derivative_neg

end QuantumLearning.Stationary.Info.Direct
