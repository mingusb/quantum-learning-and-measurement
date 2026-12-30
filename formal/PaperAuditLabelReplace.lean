import PaperAuditLabelMoments

/-!
# Averaging over all labels except the distinguished site
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Independent

open Matrix _root_.Phase _root_.Phase.Stream
open _root_.Phase.Metrology (effects_psd)
open QuantumLearning.Reset.Labels
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

variable {ι n Λ Ω : Type} [Fintype ι] [Fintype Λ] [DecidableEq n]
  {V : Submodule ℝ (Mat n)} (s : ι → Source Λ V)

variable [DecidableEq ι]

def branch (z : ι → Λ) : ι → Mat n := fun i => (s i).Z (z i)
def basePoint : ι → Mat n := fun i => (s i).X

theorem replace_one (i : ι) (A : Mat n) :
    (∑ z : ι → Λ, law s z • slot (branch s z) i A) =
      slot (basePoint s) i A := by
  let Z (j : ι) (a : Λ) := if j = i then A else (s j).Z a
  have he (z : ι → Λ) : slot (branch s z) i A = tensor (fun j => Z j (z j)) := by
    unfold slot
    congr 1
    funext j
    by_cases h : j = i <;> simp [Function.update,Z,h,branch]
  simp only [he,law]
  rw [independent_expansion (fun j => (s j).p) Z,slot]
  congr 1
  funext j
  by_cases h : j = i
  · simp [h,Z,← Finset.sum_smul,Source.mass]
  · simp [h,Z,basePoint,Source.X]

theorem replace_scored {i j : ι} (hne : j ≠ i) :
    (∑ z : ι → Λ, (law s z * score s j z) • slot (branch s z) i (s i).X) =
    slot (basePoint s) j (s j).D := by
  let Z (k : ι) (a : Λ) := if k = i then (s i).X else (s k).Z a
  let w (k : ι) (a : Λ) := (s k).p a * if k = j then (s j).score a else 1
  have he (z : ι → Λ) : slot (branch s z) i (s i).X = tensor (fun k => Z k (z k)) := by
    unfold slot
    congr 1
    funext k
    by_cases h : k = i <;> simp [Function.update,Z,h,branch]
  have hw (z : ι → Λ) : law s z * score s j z = ∏ k, w k (z k) :=
    selected_product j z (fun k => (s k).p) (s j).score
  simp only [he,hw]
  rw [independent_expansion w Z,slot]
  congr 1
  funext k
  by_cases hj : k = j
  · subst k
    simp only [Z,ite_eq_right hne,w,↓reduceIte,Source.weighted,Function.update_self,Source.D]
  · rw [Function.update_of_ne hj]
    by_cases hi : k = i
    · subst k
      simp only [Z,ite_eq_right hj,w,↓reduceIte,mul_one,← Finset.sum_smul,Source.mass,one_smul]
      rfl
    · simp only [Z,ite_eq_right hi,w,ite_eq_right hj,mul_one,basePoint,Source.X]

end QuantumLearning.PaperAudit.Independent

#print axioms QuantumLearning.PaperAudit.Independent.replace_one
#print axioms QuantumLearning.PaperAudit.Independent.replace_scored
