import PaperAuditSeveralCompact
import PaperAuditSeveralCover

/-!
# One recorded random choice gives information on all of the selected axes
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p d : ℕ} {Ω : Type} [Fintype Ω] {Q : Ω → Params p → ℝ}
    {Z : Fin d → Ω → ℝ} {W : Matrix (Fin d) (Fin d) ℝ}

def slopesOf (z : Fin d → (Params p →L[ℝ] ℝ)) : Matrix (Fin d) (Fin p) ℝ :=
  Matrix.of fun i j => z i (axis j)

lemma along (z : Fin d → (Params p →L[ℝ] ℝ)) (i : Fin d) :
    coordinate (slopesOf z) i = z i := by
  ext v
  change (fun j => z i (axis j)) ⬝ᵥ v = _
  rw [dotProduct_comm]
  exact decompose v (z i)

theorem rich (hq : StopBridge.Law Q)
    {z : Fin d → (Params p →L[ℝ] ℝ)}
    (hj : Centered Q Z (slopesOf z) W)
    {k : ℝ} (hk : 0 ≤ k) (hw : W ≤ k • (1 : Matrix (Fin d) (Fin d) ℝ)) (v : Params p) :
    ∑ i, (z i v)^2 ≤ k * StopFilter.information (observe v Q) := by
  let x := fun i => z i v
  have hh := hj.transform (singleRow x)
  have hu : StopBridge.LawBound Q (fun t => StopFilter.information (observe t Q)) :=
    ⟨hq,fun _ => le_rfl⟩
  have ht := hu.score (hh.response 0) v
  have h1 : slopesOf z *ᵥ v = x := by
    ext i
    exact congrArg (fun f : Params p →L[ℝ] ℝ => f v) (along z i)
  have h2 : x ⬝ᵥ x = ∑ i, (z i v)^2 := by simp only [dotProduct,x,pow_two]
  have he : coordinate (singleRow x * slopesOf z) 0 v = x ⬝ᵥ x := by
    rw [coordinate_apply,← Matrix.mulVec_mulVec,h1]
    rfl
  rw [he,hh.risk,singleRow_diagonal,h2] at ht
  have hp := projected hw x
  rw [one_mulVec,h2] at hp
  exact cancel (hq.smooth v).information_nonneg hk (by positivity) ht hp

#print axioms along
#print axioms rich
end QuantumLearning.Several.Fisher
