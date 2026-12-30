import LearnBridgeLineWickSum

/-!
# Identifying the classical insertion drive with the lower-bound ket
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : ℝ → Op H} {G : ℝ}

open Wick.Receiver (stock)
variable [Fintype ι] (R : Receiver ι H G)
variable {M : ℝ} {z : Line}

def setting (i : ι) (h : ‖R.input‖ = 1) : Setting H G where
  input := R.input
  unit := h
  field t := R.strength i • R.field i t
  strong := (R.strong i).const_smul (R.strength i)
  hermitian t := by rw [star_smul,star_trivial,(R.hermitian i t).star_eq]
  small t := by
    rw [norm_smul,Real.norm_of_nonneg (R.nonneg i)]
    exact (mul_le_of_le_one_right (R.nonneg i) (R.small i t)).trans
      ((single_le_sum (f := R.strength) (fun j _ => R.nonneg j) (mem_univ i)).trans R.total)

theorem same_generator (i : ι) (h : ‖R.input‖ = 1) (z : Line) (x : Seed) :
    directed R i (mix (cosine z (R.strength i)) (sine z (R.strength i)) x) =
      pulse ((setting R i h).drive x z.1) (√z.2) := by
  funext t
  simp only [directed,mix_wave,sample,Receiver.factor,pulse,Setting.drive,Setting.base,setting]
  simp only [← Complex.coe_smul,smul_smul,Complex.ofReal_mul]
  congr 1
  ring

theorem face_inner (F : ℝ → Op H) :
    face R F 1 [] = inner ℂ (evolve F 0 1 R.input) (R.observe (evolve F 0 1 R.input)) := by
  rw [face,← ContinuousLinearMap.adjoint_inner_right]
  have hh : R.product (stock []) = R.observe := by
    change R.product [middle ι] = _
    rw [Receiver.product_cons,show R.product [] = 1 from rfl,mul_one]
    rfl
  rw [hh]
  rfl

theorem output_line (i : ι) (hu : ‖R.input‖ = 1) (h : admissible M s z) :
    R.response (spike i h) = ∫ x,
      inner ℂ ((setting R i hu).out x z.1 (√z.2) 1)
        (R.observe ((setting R i hu).out x z.1 (√z.2) 1)) ∂seeds := by
  rw [wick_line R i h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [same_generator R i hu,face_inner]
  rfl

open Control.Readout (effect)
variable {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem output_effect (i : ι) (hu : ‖R.input‖ = 1) (h : admissible M s z)
    (W : H →L[ℂ] L) (hW : R.observe = effect W) :
    (R.response (spike i h)).re =
      ∫ x, ‖W ((setting R i hu).out x z.1 (√z.2) 1)‖^2 ∂seeds := by
  have he (v : H) : inner ℂ v (R.observe v) = ((‖W v‖^2:ℝ):ℂ) := by
    rw [hW,effect,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [output_line R i hu h,he,integral_complex_ofReal,Complex.ofReal_re]

#print axioms output_line
#print axioms output_effect

end Expansion
end Lines
end QuantumLearning.Stationary
