import ResetBridgeMeter
import ResetBridgeReports

/-!
# Removing a report's invisible block on the nominal kernel

For a square amplitude U of the nominal process and a generalized
inverse G, keep only the action T of the report on U.  Completing T
with zero kernel compression gives a continuous representative.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


variable {U G F K T Y Z W : Mat n}


def complete (U G T : Mat n) : Mat n :=
  T*G + (T*G)ᴴ - (U*G)*(T*G)

omit [DecidableEq n] [Nonempty n] in
lemma complete_continuous (U G : Mat n) : Continuous (complete U G) := by
  unfold complete
  fun_prop

omit [DecidableEq n] [Nonempty n] in
lemma complete_mul (hp : (U*G).IsHermitian) (hu : U*G*U = U) (hk : K.IsHermitian) :
    (complete U G (K*U)).IsHermitian ∧ complete U G (K*U)*U = K*U := by
  rw [complete,Matrix.mul_assoc K U G,conjTranspose_mul,hp.eq,hk.eq]
  constructor
  · rw [Matrix.IsHermitian]
    simp only [conjTranspose_sub,conjTranspose_add,conjTranspose_mul,hk.eq,hp.eq]
    rw [Matrix.mul_assoc (U*G) K (U*G),add_comm]
  · rw [sub_mul,add_mul,Matrix.mul_assoc K,hu,Matrix.mul_assoc (U*G) (K*(U*G)),
      Matrix.mul_assoc K,hu,Matrix.mul_assoc (U*G),add_sub_cancel_right]

omit [DecidableEq n] [Nonempty n] in
theorem complete_agrees (hp : (U*G).IsHermitian) (hu : U*G*U = U) (hk : K.IsHermitian)
    (hd : D = W*Uᴴ + U*Wᴴ) :
    rp D (complete U G (K*U)) = rp D K := by
  obtain ⟨hl,he⟩ := complete_mul hp hu hk
  have he' := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_mul,hl.eq,hk.eq] at he'
  rw [hd,rp,rp,add_mul,add_mul,trace_add,trace_add,Matrix.mul_assoc W,
    Matrix.mul_assoc W,he',trace_mul_cycle U,trace_mul_cycle U,he]

omit [Nonempty n] in
lemma square_data (hx : X.PosSemidef) :
    ∃ U G : Mat n, X = U*Uᴴ ∧ (U*G).IsHermitian ∧ U*G*U = U := by
  let U := CFC.sqrt X
  have hu : U.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  obtain ⟨G,hg,hc,he⟩ := commuting_inverse hu
  refine ⟨U,G,?_,?_,he⟩
  · rw [hu.eq,CFC.sqrt_mul_sqrt_self _ hx.nonneg]
  · rw [Matrix.IsHermitian,conjTranspose_mul,hg.eq,hu.eq,hc]

omit [Nonempty n] in
lemma Surface.amplitude (h : Surface V f A) (hx : f 0 = U*Uᴴ) (v : E) :
    ∃ W : Mat n, A v = W*Uᴴ + U*Wᴴ := by
  obtain ⟨_,_,_,_,_,W,hw⟩ := curve_data (by norm_num : (0:ℝ) ∈ Set.Ioo (-1) 1)
    (fun x _ => h.valid (x • v)) (h.slope v) ((at_origin f v).trans hx)
  exact ⟨W,hw⟩

end Precision
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Precision.complete_agrees
#print axioms QuantumLearning.Reset.Precision.square_data
#print axioms QuantumLearning.Reset.Precision.Surface.amplitude
