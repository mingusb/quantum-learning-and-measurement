import LearnBridgeFockContractions

/-!
# The recursion for a distinguished field at an arbitrary contour position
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

theorem ordered_moment (h : (L ++ x₀::S).Pairwise (· ≤ ·))
    (hk : (L++S).length ≤ k) :
    moment A k (L++x₀::S) =
      ((L++S).map fun y => link A x₀ y * moment A k ((L++S).erase y)).sum := by
  have hs : (L++S).Pairwise (· ≤ ·) :=
    h.sublist ((List.Sublist.refl S).cons x₀ |>.append_left _)
  have hl := List.pairwise_append.mp h
  have h₁ : ∀ y ∈ L, y ≤ x₀ := fun y hy => hl.2.2 y hy _ List.mem_cons_self
  have h₂ := (List.pairwise_cons.mp hl.2.1).1
  rw [List.length_append] at hk
  rw [moment_split A k h,wordKet,sandwich,moment_left A hs h₁ (by omega),
    moment_right A hs h₂ (by omega),List.map_append,List.sum_append]

theorem wick_rule (x₀ : α) (hk : L.length ≤ k) :
    moment A k (x₀::L) =
      (L.map fun y => link A x₀ y * moment A k (L.erase y)).sum := by
  have hp := List.perm_insertionSort (· ≤ ·) (x₀::L)
  have hs := List.pairwise_insertionSort (· ≤ ·) (x₀::L)
  obtain ⟨l,r,he⟩ := List.append_of_mem (hp.mem_iff.mpr List.mem_cons_self)
  rw [he] at hp hs
  have hm := (List.perm_middle.symm.trans hp).cons_inv
  rw [← moment_perm A k hp,ordered_moment A hs (hm.length_eq.trans_le hk)]
  refine Eq.trans ?_ ((hm.map _).sum_eq)
  exact congrArg List.sum (List.map_congr_left fun y _ =>
    congrArg (_ * ·) (moment_perm A k (hm.erase y)))

theorem odd_moment (h : L.length = 2*n+1) (hk : L.length ≤ k) :
    moment A k L = 0 := by
  induction n generalizing L with
  | zero =>
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (by simpa using h)
    rw [ha,moment_single]
  | succ n ih =>
    cases L with
    | nil => simp at h
    | cons a r =>
      rw [List.length_cons] at h hk
      rw [wick_rule A a (by omega)]
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      have he := List.length_erase_of_mem hy
      rw [ih (by omega) (by omega),mul_zero]

#print axioms wick_rule
#print axioms odd_moment

end Boson
end QuantumLearning.Stationary
