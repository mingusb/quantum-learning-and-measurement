import LearnBridgeAveragingFailure
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Fourth-order control of the short-exposure coherence remainder
-/

open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Control.Counterexample

open Spin Mesh Probe
variable {T t : ℝ} {q p n : ℕ}

open Asymptotics NormedSpace

def z (x : ℝ) : ℂ := -2 * Complex.I * x

def response (A : Op Space) (x : ℝ) := expect initial (exp (z x • A))

def cubicApprox (A : Op Space) (x : ℝ) :=
  ∑ i ∈ range 4, ((i.factorial:ℂ)⁻¹ * z x ^ i) * expect initial (A^i)

theorem remainder (A : Op Space) :
    (fun x => response A x - cubicApprox A x) =O[𝓝 0] (fun x : ℝ => x^4) := by
  have ht : Tendsto (fun x => z x • A) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x => z x • A) := by unfold z; fun_prop
    simpa [z] using hc.tendsto 0
  have he := (exp_hasFPowerSeriesAt_zero (𝕂 := ℂ) (𝔸 := Op Space)).isBigO_sub_partialSum_pow 4
  have hb : (fun x => ‖z x • A‖) =O[𝓝 0] (fun x : ℝ => x) := by
    refine IsBigO.of_bound (2 * ‖A‖) (Eventually.of_forall fun x => ?_)
    simp only [z,norm_smul,norm_mul,norm_neg,Complex.norm_I,norm_norm,RCLike.norm_ofNat,norm_one,
      Complex.norm_real]
    exact le_of_eq (by ring)
  have h := (he.comp_tendsto ht).trans (hb.pow 4)
  have hm := ((expect initial).isBigO_comp _ _).trans h
  simpa only [Function.comp_apply,zero_add,map_sub,response,cubicApprox,
    FormalMultilinearSeries.partialSum,expSeries_apply_eq,smul_pow,map_sum,map_smul,
    smul_eq_mul,mul_assoc] using hm

#print axioms remainder

end QuantumLearning.Control.Counterexample
