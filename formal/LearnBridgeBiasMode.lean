import LearnBridgeBiasPair

/-!
# Bias of the guarded untruncated estimate for both signed mode matrices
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

def read (B : BinaryDevice) (T : Tuning M G) (y : Data ι k) : Feature ι :=
  fun i => T.estimate (fun z => raw B (y (i.1,z))) i.2.1 i.2.2

def mean (L : Law X) (F : X → Feature ι) : Feature ι := fun i => L.mix fun y => F y i

def biasCost (T : Tuning M G) := 4 * (loss T/T.amp^2)

theorem biasCost_pos (T : Tuning M G) : 0 < biasCost T := by
  have := loss_pos T
  have := T.positive
  unfold biasCost
  positivity

theorem mean_combine (L : Law X) (f : X → Bool → Bool → ℂ) :
    L.mix (fun x => Spectrum.combine (f x)) = Spectrum.combine (fun a b => L.mix (fun x => f x a b)) := by
  simp only [Spectrum.combine,mix_sub,mix_add,mix_left]

theorem bias (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (hk : 0 < k) :
    ‖mean (observe B T P n k) (read B T) - target P n‖ ≤
      biasCost T * √((B.ρ+P.both n)*(1+B.ρ))/(k*B.κ) := by
  have := B.contrast
  have := biasCost_pos T
  rw [add_comm 1 B.ρ]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  rintro ⟨e,i,j⟩
  simp only [mean,read,target,Pi.sub_apply,Tuning.estimate,mean_combine,P.mode_parts,
    Spectrum.combine_sub]
  refine (Spectrum.combine_bound _).trans ((sum_le_sum fun a _ =>
    sum_le_sum fun b _ => pair_bias B T P n hk e (i,a) (j,b)).trans_eq ?_)
  rw [Fintype.sum_bool,Fintype.sum_bool,biasCost]
  ring

#print axioms bias

end Original
end Dark
end QuantumLearning.Stationary
