import LearnBridgeFockWord

/-!
# Vacuum moments and contractions in a linear order
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
variable {α : Type} {L S : List α} {j : ℕ} {x₀ y₀ : α} (A : α → E)
variable [LinearOrder α]

def moment (k : ℕ) (L : List α) :=
  inner ℂ (vacuum E) (wordKet A k (L.insertionSort (· ≤ ·)))

def link (x y : α) := if x ≤ y then inner ℂ (A x) (A y) else inner ℂ (A y) (A x)

theorem link_left (h : x₀ ≤ y₀) : link A x₀ y₀ = inner ℂ (A x₀) (A y₀) :=
  ite_eq_left h

theorem link_right (h : y₀ ≤ x₀) : link A x₀ y₀ = inner ℂ (A y₀) (A x₀) := by
  rcases h.eq_or_lt with hh | hh
  · subst y₀
    exact link_left _ le_rfl
  exact ite_eq_right hh.not_ge

theorem moment_perm (k : ℕ) (h : L.Perm S) : moment A k L = moment A k S := by
  have h' : L.insertionSort (· ≤ ·) = S.insertionSort (· ≤ ·) :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
      (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
      ((List.perm_insertionSort _ _).trans (h.trans (List.perm_insertionSort _ _).symm))
  rw [moment,moment,h']

theorem moment_nil (k : ℕ) : moment A k [] = 1 := by
  change inner ℂ (vacuum E) (vacuum E) = 1
  rw [inner_self_eq_norm_sq_to_K,vacuum_norm]
  simp

theorem moment_single (k : ℕ) (a : α) : moment A k [a] = 0 := by
  change inner ℂ (vacuum E) (field k (A a) (vacuum E)) = 0
  rw [vacuum_field,lower_vacuum,inner_zero_right]

theorem moment_split (k : ℕ) (h : (L ++ S).Pairwise (· ≤ ·)) :
    moment A k (L ++ S) = inner ℂ (wordKet A k L.reverse) (wordKet A k S) := by
  rw [moment,h.insertionSort_eq,wordKet_inner]

theorem sandwich (f : E) (v w : Space E) (k : ℕ) :
    inner ℂ v (field k f w) =
      inner ℂ (lowerOp k f v) w + inner ℂ v (lowerOp k f w) := by
  change inner ℂ v (raiseOp k f w + lowerOp k f w) = _
  rw [inner_add_right,← ContinuousLinearMap.adjoint_inner_left]
  rfl

omit [LinearOrder α] in
theorem list_inner_left (u : α → Space E) (v : Space E) (L : List α) :
    inner ℂ (L.map u).sum v = (L.map fun x => inner ℂ (u x) v).sum := by
  induction L with
  | nil => simp
  | cons a r ih => simp only [List.map_cons,List.sum_cons,inner_add_left,ih]

omit [LinearOrder α] in
theorem list_inner_right (u : α → Space E) (v : Space E) (L : List α) :
    inner ℂ v (L.map u).sum = (L.map fun x => inner ℂ v (u x)).sum := by
  induction L with
  | nil => simp
  | cons a r ih => simp only [List.map_cons,List.sum_cons,inner_add_right,ih]

#print axioms moment_split
#print axioms sandwich

end Boson
end QuantumLearning.Stationary
