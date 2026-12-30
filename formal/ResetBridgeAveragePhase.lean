import ResetBridgeGap
import WordFamilyList
import FisherPhysical

/-!
# Reducing the phase program of a homogeneous word to a single copy
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}


def average (Z : Fin M → Mat n) := (M:ℝ)⁻¹ • ∑ i, Z i

omit [Nonempty n] in
lemma average_cross {Z : Fin M → Mat n} (hm : 0 < M) (hz : ∀ i, cross V (Z i)) :
    cross V (average Z) := by
  have hc : Convex ℝ {W | cross V W} :=
    fun _ h _ k _ _ ha hb he => cross.mix h k ha hb he
  have hp : 0 < (M:ℝ) := by exact_mod_cast hm
  rw [average,Finset.smul_sum]
  exact hc.sum_mem (fun _ _ => by positivity) (by simp [hp.ne']) (fun i _ => hz i)

omit [DecidableEq n] [Nonempty n] in
lemma average_loss (Z : Fin M → Mat n) (hm : 0 < M) (X : Mat n) :
    scaledLoss M X (average Z) =
      Phase.Stream.listLoss (n := fun _ : Fin M => n) (fun _ => X) Z := by
  have hp : (M:ℝ) ≠ 0 := by positivity
  rw [scaledLoss,average,rp_smul,rp_sum,Phase.Stream.listLoss,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

omit [DecidableEq n] [Nonempty n] in
lemma average_score (Z : Fin M → Mat n) (hm : 0 < M) (X D : Mat n) :
    rScore M X D (average Z) =
      Phase.Stream.phaseScore (n := fun _ : Fin M => n) (fun _ => X) (fun _ => D) Z := by
  have hp : (M:ℝ) ≠ 0 := by positivity
  rw [rScore,average_loss Z hm,average,Matrix.mul_smul,Matrix.mul_sum,trace_smul,trace_sum,
    Complex.real_smul,Complex.mul_im,Complex.im_sum,Complex.ofReal_re,Complex.ofReal_im,
    Phase.Stream.phaseScore,Phase.Stream.listSlope]
  field_simp
  ring

def wordR (V : Submodule ℝ (Mat n)) (M : ℕ) (X D : Mat n) :=
  Phase.Stream.rSigma (n := fun _ : Fin M => n) (fun _ => V) (fun _ => X) (fun _ => D)

theorem phase_shrink (hv : traceless V) (hx : proc V X) (hm : 0 < M) (D : Mat n) :
    wordR V M X D ≤ R V M X D := by
  obtain ⟨Z,⟨hz,_,hl⟩,he⟩ := (Phase.Stream.rSigma_greatest (n := fun _ : Fin M => n)
    (V := fun _ => V) (X := fun _ => X) (fun _ => hv) (fun _ => hx) (fun _ => D)).1
  rw [wordR,← he,← average_score Z hm X D]
  exact rScore_le_R hv hx D (average_cross hm hz) (by rwa [average_loss Z hm])

omit [Nonempty n] in
theorem word_information (V : Submodule ℝ (Mat n)) (M : ℕ) (X D : Mat n) :
    Phase.Stream.jAll (n := fun _ : Fin M => n) (fun _ => V) (fun _ => X) (fun _ => D)
      = jAll V M X D := by
  rfl

end Precision
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Precision.phase_shrink
#print axioms QuantumLearning.Reset.Precision.word_information
