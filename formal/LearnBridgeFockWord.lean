import LearnBridgeFockSpectral

/-!
# Lowering a finite ordered product of cutoff fields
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

def wordKet (k : ℕ) : List α → Space E
  | [] => vacuum E
  | a :: r => field k (A a) (wordKet k r)

theorem wordKet_support (k : ℕ) (r : List α) :
    Supported r.length (wordKet A k r) := by
  induction r with
  | nil => exact cut_vacuum _
  | cons y r ih => exact field_support _ _ ih

theorem erase_later [DecidableEq α] {R : α → α → Prop}
    (ha : ∀ a b, R a b → R b a → a = b) (h : (x₀::L).Pairwise R) (hy : y₀ ∈ L) :
    (x₀::L).erase y₀ = x₀ :: L.erase y₀ := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ => ha a b) (h.erase _)
    (h.sublist (List.erase_sublist.cons_cons _)) ?_
  have hh := (((List.perm_cons_erase hy).cons x₀).trans (List.Perm.swap _ _ _)).erase y₀
  rwa [List.erase_cons_head] at hh

theorem annihilate [DecidableEq α] {R : α → α → Prop}
    (ha : ∀ a b, R a b → R b a → a = b) (f : E)
    (hs : L.Pairwise R) (hk : L.length ≤ k) :
    lowerOp k f (wordKet A k L) =
      (L.map fun y => inner ℂ f (A y) • wordKet A k (L.erase y)).sum := by
  induction L with
  | nil => exact lower_vacuum _ _
  | cons a L ih =>
    have hl : L.length < k := hk
    rw [wordKet,lower_field f (A a) hl (wordKet_support A _ _),
      ih hs.tail hl.le,List.map_cons,List.sum_cons,List.erase_cons_head,map_list_sum,List.map_map]
    refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun y hy => ?_))
    rw [Function.comp_apply,map_smul,erase_later ha hs hy,wordKet]

theorem wordKet_inner (k : ℕ) (L S : List α) :
    inner ℂ (wordKet A k L.reverse) (wordKet A k S) =
      inner ℂ (vacuum E) (wordKet A k (L++S)) := by
  induction L using List.reverseRecOn generalizing S with
  | nil => rfl
  | append_singleton L a ih =>
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,wordKet,
      ← ContinuousLinearMap.adjoint_inner_right,
      show (field k (A a)).adjoint = field k (A a) from field_self _ _,
      List.append_assoc,List.singleton_append]
    exact ih (a::S)

#print axioms annihilate
#print axioms wordKet_inner

end Boson
end QuantumLearning.Stationary
