import VectorRecords
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

abbrev Profile (p : ℕ) := Fin p → ℝ

structure Sorted (x : Profile p) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  ordered : Antitone x

def Supported (x : Profile p) (k : ℕ) : Prop := ∀ i, k ≤ i.val → x i = 0

def tail (x : Profile p) (j : ℕ) := ∑ i : Fin p with j ≤ i.val, x i
def TailLE (x y : Profile p) : Prop := ∀ j, tail x j ≤ tail y j

variable {x y z : Profile p} {j k : ℕ}

theorem sorted_zero (p : ℕ) : Sorted (0 : Profile p) :=
  ⟨fun _ => le_rfl,fun _ _ _ => le_rfl⟩

theorem Sorted.sum {H : Type} [Fintype H] {X : H → Profile p} (h : ∀ a, Sorted (X a)) :
    Sorted (fun i => ∑ a, X a i) :=
  ⟨fun i => sum_nonneg (fun a _ => (h a).nonneg i),
    fun _ _ hi => sum_le_sum (fun a _ => (h a).ordered hi)⟩

@[simp] theorem tail_zero (x : Profile p) : tail x 0 = ∑ i, x i := by simp [tail]

theorem tail_sum {H : Type} [Fintype H] (X : H → Profile p) (j : ℕ) :
    tail (fun i => ∑ a, X a i) j = ∑ a, tail (X a) j := by
  unfold tail
  rw [sum_comm]

theorem tail_add (x y : Profile p) (j : ℕ) :
    tail (fun i => x i + y i) j = tail x j + tail y j := by
  simp only [tail,sum_add_distrib]

theorem tail_mul (x : Profile p) (c : ℝ) (j : ℕ) :
    tail (fun i => c * x i) j = c * tail x j := by
  simp only [tail,Finset.mul_sum]

theorem tail_cons (x : Profile p) (hj : j < p) :
    tail x j = x ⟨j,hj⟩ + tail x (j+1) := by
  have he : (univ.filter fun i : Fin p => j ≤ i.val) =
      insert ⟨j,hj⟩ (univ.filter fun i : Fin p => j+1 ≤ i.val) := by
    ext i
    simp only [mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]
    omega
  unfold tail
  rw [he,sum_insert]
  simp

theorem tail_out (x : Profile p) (hj : p ≤ j) : tail x j = 0 := by
  unfold tail
  exact sum_eq_zero fun i hi => False.elim (by have := (mem_filter.mp hi).2; omega)

theorem tail_nonneg (hx : ∀ i, 0 ≤ x i) (j : ℕ) : 0 ≤ tail x j :=
  sum_nonneg fun i _ => hx i

theorem Supported.tail_zero (hx : Supported x k) (hj : k ≤ j) : tail x j = 0 :=
  sum_eq_zero fun i hi => hx i (hj.trans (mem_filter.mp hi).2)

theorem Supported.full (x : Profile p) : Supported x p := fun i hi => by omega

theorem Sorted.zero_from (hx : Sorted x) {i : Fin p} (hi : x i = 0) :
    Supported x i.val := by
  intro l hl
  exact le_antisymm ((hx.ordered hl).trans_eq hi) (hx.nonneg l)

theorem tail_mono (h : ∀ i, x i ≤ y i) : TailLE x y :=
  fun _ => sum_le_sum fun i _ => h i

theorem TailLE.trans (h₁ : TailLE x y) (h₂ : TailLE y z) : TailLE x z :=
  fun j => (h₁ j).trans (h₂ j)

theorem TailLE.total (h : TailLE x y) : ∑ i, x i ≤ ∑ i, y i := by
  simpa only [tail_zero] using h 0

theorem TailLE.drops (h : TailLE x y) (hx : ∀ i, 0 ≤ x i)
    (hy : Supported y k) : Supported x k := by
  intro i hi
  have hh := h i.val
  rw [tail_cons x i.isLt,hy.tail_zero hi] at hh
  exact le_antisymm ((le_add_of_nonneg_right (tail_nonneg hx _)).trans hh) (hx i)

#print axioms tail_cons
#print axioms tail_sum
#print axioms TailLE.drops
end Phase.MemorySchedule
