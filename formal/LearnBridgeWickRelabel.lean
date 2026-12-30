import LearnBridgeWickJoint

/-!
# Arbitrary endpoint permutations of a matching give the same integrated word
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open QuantumLearning.Stationary.Dual

variable {G B C d : ℝ} {p : ℕ} {P Q : Spectrum ι M}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}
variable {k N : ℕ}


abbrev Matching (k : ℕ) := Equiv.Perm (Fin (2*k))

def matching (P : Spectrum ι M) (u : Labels ι k) (t : Row ℝ (2*k)) (σ : Matching k) :=
  bonds P k (u ∘ σ) (t ∘ σ)

theorem matching_int (P : Spectrum ι M) (h : Tested f B) (u : Labels ι k)
    (l : List (Stamp ι)) (σ : Matching k) :
    Integrable (fun t => matching P u t σ * f (stamps u t ++ l)) (cube (2*k)) := by
  have hm : Measurable (fun t : Row ℝ (2*k) => t ∘ σ) :=
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  have hs := (bonds_strong P _ (u ∘ σ)).comp_measurable hm
  refine (integrable_const (M^k*B)).mono' (hs.mul
    (h.stamps_strong u l)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul (bonds_bound _ _ _ _) (h.bounded _) (norm_nonneg _)
    (pow_nonneg P.nonneg _)

theorem matching_average (P : Spectrum ι M) (h : Tested f B) (u : Labels ι k)
    (l : List (Stamp ι)) (σ : Matching k) :
    (∫ t, matching P u t σ * f (stamps u t ++ l) ∂cube (2*k)) =
      average P f l (u ∘ σ) := by
  refine Eq.trans ?_ (cube_perm σ (fun t => bonds P k (u ∘ σ) t * f (stamps (u ∘ σ) t ++ l)))
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  exact congrArg (matching P u t σ * ·) (h.symmetric ((stamps_perm u t σ).symm.append_right l))

namespace Receiver

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : Receiver ι H G)

theorem matching_joint (P : Spectrum ι M) (h : Tested f B) (l : List (Stamp ι))
    (σ : Matching k) :
    (∑ u : Labels ι k, R.sizes u *
      ∫ t, matching P u t σ * f (stamps u t ++ l) ∂cube (2*k)) = R.joint P k f l := by
  let e : Labels ι k ≃ Labels ι k :=
    ⟨fun u => u ∘ σ,fun u => u ∘ σ.symm,
      fun u => by funext i; simp,fun u => by funext i; simp⟩
  unfold joint
  refine Fintype.sum_equiv e _ _ fun u => ?_
  change _ = R.sizes (u ∘ σ) * average P f l (u ∘ σ)
  rw [R.sizes_perm,matching_average P h]

#print axioms matching_average
#print axioms matching_joint

end Receiver
end Wick
end QuantumLearning.Stationary
