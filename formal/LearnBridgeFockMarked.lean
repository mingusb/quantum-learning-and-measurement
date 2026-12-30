import LearnBridgeFockRescale

/-!
# Removing the control observable from the ordered list of bath fields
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
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)
open Wick
variable {ι : Type} [Fintype ι] {M G : ℝ}
    (P : Spectrum ι M) (R : Receiver ι H G)
open Wick.Receiver (stock)

def marked (l : List (Stamp ι)) := l.filter (fun z => z.label.isSome)

omit [Fintype ι] in
theorem marked_stamps (u : Row (Slot ι) n) (t : Row ℝ n) :
    marked (stamps u t) = stamps u t := by
  apply List.filter_eq_self.mpr
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  rfl

theorem marked_sorted (u : Row (Slot ι) n) (t : Row ℝ n) :
    marked (stock (stamps u t)) = sorted (stamps u t) := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    ((List.pairwise_insertionSort (· ≤ ·) (stamps u t ++ [middle ι])).sublist
      (List.filter_sublist)) (List.pairwise_insertionSort _ _) ?_
  refine ((List.perm_insertionSort (· ≤ ·) (stamps u t ++ [middle ι])).filter
    (fun z => z.label.isSome)).trans ?_
  rw [List.filter_append]
  change (marked (stamps u t) ++ []).Perm _
  rw [marked_stamps,List.append_nil]
  exact (List.perm_insertionSort _ _).symm

theorem marked_length (u : Row (Slot ι) n) (t : Row ℝ n) :
    (marked (stock (stamps u t))).length = n := by
  rw [marked_sorted,sorted_length,stamps,List.length_ofFn]

#print axioms marked_sorted

end Boson
end QuantumLearning.Stationary
