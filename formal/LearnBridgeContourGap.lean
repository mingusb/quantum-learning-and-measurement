import LearnBridgeContour

/-!
# The two gaps in a fixed contour word that receive new operators
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

def cut {α : Type*} [LinearOrder α] (x : α) : List α → ℕ
  | [] => 0
  | y :: l => if x ≤ y then 0 else cut x l + 1

section
variable {α : Type*} [LinearOrder α] {u v : α}

theorem cut_bound (u : α) (l : List α) : cut u l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [cut,List.length_cons]
    split <;> omega

theorem cut_mono (h : u ≤ v) (l : List α) : cut u l ≤ cut v l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [cut,cut]
    split_ifs <;> first | omega | grind

theorem sorted_insert (u : α) (l : List α) :
    l.orderedInsert (· ≤ ·) u = l.take (cut u l) ++ u :: l.drop (cut u l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : u ≤ a <;> simp [List.orderedInsert_cons,cut,ha,ih]

def between (l : List α) (i j : ℕ) := (l.drop i).take (j-i)

theorem sorted_insert_pair (h : u ≤ v) (l : List α) :
    (l.orderedInsert (· ≤ ·) v).orderedInsert (· ≤ ·) u =
      l.take (cut u l) ++ u :: (between l (cut u l) (cut v l) ++ v :: l.drop (cut v l)) := by
  induction l with
  | nil => simp [cut,h,between]
  | cons a l ih =>
    by_cases ha : v ≤ a
    · simp [List.orderedInsert_cons,cut,ha,h,h.trans ha,between]
    by_cases hu : u ≤ a
    · simp [List.orderedInsert_cons,cut,ha,hu,between,sorted_insert]
    simp [List.orderedInsert_cons,cut,ha,hu,between,ih]
end

theorem sorted_pair {u v : Stamp ι} (h : u ≤ v) (l : List (Stamp ι)) :
    sorted (u :: v :: l) =
      (sorted l).take (cut u (sorted l)) ++
        u :: (between (sorted l) (cut u (sorted l)) (cut v (sorted l)) ++
          v :: (sorted l).drop (cut v (sorted l))) :=
  sorted_insert_pair h _

#print axioms cut_mono
#print axioms sorted_pair

end Wick
end QuantumLearning.Stationary
