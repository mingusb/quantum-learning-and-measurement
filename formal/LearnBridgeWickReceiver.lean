import LearnBridgeContourRegular
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Interaction-picture receivers and their system word at a list of contour times
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Operator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

structure Receiver (ι : Type) [Fintype ι] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (G : ℝ) where
  input : H
  initial : ‖input‖ ≤ 1
  observe : Operator H
  contraction : ‖observe‖ ≤ 1
  field : ι → ℝ → Operator H
  strong : ∀ a, StronglyMeasurable (field a)
  hermitian : ∀ a t, IsSelfAdjoint (field a t)
  small : ∀ a t, ‖field a t‖ ≤ 1
  strength : ι → ℝ
  nonneg : ∀ a, 0 ≤ strength a
  total : ∑ a, strength a ≤ G

namespace Receiver

variable (R : Receiver ι H G)

def factor (a : Tag ι) (t : ℝ) : Operator H :=
  match a with
  | none => R.observe
  | some (false,i) => Complex.I • R.field i t
  | some (true,i) => -Complex.I • R.field i t

theorem factor_bound (a : Tag ι) (t : ℝ) : ‖R.factor a t‖ ≤ 1 := by
  rcases a with _ | ⟨_|_,i⟩
  · exact R.contraction
  all_goals simpa [factor,norm_smul] using R.small i t

theorem factor_strong (a : Tag ι) : StronglyMeasurable (R.factor a) := by
  rcases a with _ | ⟨_|_,i⟩
  · exact stronglyMeasurable_const
  · exact (show StronglyMeasurable (fun _ : ℝ => Complex.I) from stronglyMeasurable_const).smul (R.strong i)
  exact (show StronglyMeasurable (fun _ : ℝ => -Complex.I) from stronglyMeasurable_const).smul (R.strong i)

def product (l : List (Stamp ι)) : Operator H :=
  (l.map (fun u => R.factor u.label u.date)).prod

theorem product_append (l r : List (Stamp ι)) :
    R.product (l ++ r) = R.product l * R.product r := by
  rw [product,List.map_append,List.prod_append]
  rfl

theorem product_cons (u : Stamp ι) (l : List (Stamp ι)) :
    R.product (u :: l) = R.factor u.label u.date * R.product l := by
  rw [product,List.map_cons,List.prod_cons]
  rfl

theorem product_bound (l : List (Stamp ι)) : ‖R.product l‖ ≤ 1 := by
  induction l with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons u l ih =>
    rw [product_cons]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (R.factor_bound _ _)).trans ih)

def value (l : List (Stamp ι)) := inner ℂ R.input (R.product l R.input)

def word (l : List (Stamp ι)) := R.value (sorted (l ++ [middle ι]))

theorem value_bound (l : List (Stamp ι)) : ‖R.value l‖ ≤ 1 :=
  (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) R.initial).trans
    (((R.product l).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (R.product_bound _)).trans R.initial)))

theorem word_symmetric : Symmetric R.word := fun h =>
  congrArg R.value (sorted_perm (h.append_right _))

#print axioms factor_bound
#print axioms value_bound
#print axioms word_symmetric

end Receiver
end Wick
end QuantumLearning.Stationary
