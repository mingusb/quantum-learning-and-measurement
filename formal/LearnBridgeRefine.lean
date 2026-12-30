import LearnBridgeCollisions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dyadic refinement of half-open ordered time boxes
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control.Mesh

variable {n m k : ℕ} {T h : ℝ}

def step (T : ℝ) (m : ℕ) := T / (m : ℝ)

def cell (T : ℝ) (i : Fin m) :=
  Set.Ico ((i.val : ℝ) * step T m) (((i.val : ℝ) + 1) * step T m)

def box (T : ℝ) (r : Cells n m) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => cell T (r i)

theorem step_pos (hT : 0 < T) (hm : 0 < m) : 0 < step T m := by unfold step; positivity

theorem box_measurable (T : ℝ) (r : Cells n m) : MeasurableSet (box T r) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem mem_box {r : Cells n m} {x : Fin n → ℝ} :
    x ∈ box T r ↔ ∀ i, x i ∈ cell T (r i) := by simp [box]

theorem cells_ordered (hT : 0 < T) {i j : Fin m} (hij : i < j)
    {s t : ℝ} (hs : s ∈ cell T i) (ht : t ∈ cell T j) : s < t := by
  have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  exact hs.2.trans_le ((mul_le_mul_of_nonneg_right h
    (step_pos hT (Nat.pos_of_ne_zero (by omega))).le).trans ht.1)

def refineIndex (i : Fin m) (j : Fin 2) : Fin (2*m) := ⟨2*i.val+j.val, by omega⟩

def child (r : Cells n m) (y : Cells n 2) : Cells n (2*m) :=
  fun i => refineIndex (r i) (y i)

theorem child_injective (n m : ℕ) :
    Function.Injective (fun p : Cells n m × Cells n 2 => child p.1 p.2) := by
  intro p q h
  have hh (i : Fin n) :
      2*(p.1 i).val+(p.2 i).val = 2*(q.1 i).val+(q.2 i).val :=
    congrArg Fin.val (congrFun h i)
  apply Prod.ext
  · funext i
    have := hh i
    omega
  · funext i
    have := hh i
    omega

theorem half_step (T : ℝ) (m : ℕ) : step T (2*m) = step T m / 2 := by
  simp only [step, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem cell_split {i : Fin m} {s : ℝ} (hs : s ∈ cell T i) :
    ∃ j : Fin 2, s ∈ cell T (refineIndex i j) := by
  obtain ⟨h₁,h₂⟩ := hs
  by_cases h : s < ((i.val : ℝ) + 1/2) * step T m
  · refine ⟨0, ?_⟩
    simp only [cell, refineIndex, Set.mem_Ico, Fin.val_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_zero, half_step]
    constructor <;> linarith
  · refine ⟨1, ?_⟩
    simp only [cell, refineIndex, Set.mem_Ico, Fin.val_one, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, half_step]
    constructor <;> linarith

theorem box_split {r : Cells n m} {x : Fin n → ℝ} (hx : x ∈ box T r) :
    ∃ y : Cells n 2, x ∈ box T (child r y) := by
  choose y hy using fun i => cell_split (mem_box.mp hx i)
  exact ⟨y, mem_box.mpr hy⟩

#print axioms cells_ordered
#print axioms box_split

end QuantumLearning.Control.Mesh
