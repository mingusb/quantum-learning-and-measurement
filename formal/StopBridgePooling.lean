import StopBridgeCutoff
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

variable {x y : Profile p} {k j : ℕ}

namespace Cutoff
variable (c : Cutoff y k)

def level := mean y k c.index

def pool : Profile p := fun i =>
  if i.val < c.index then y i else if i.val < k then c.level else 0

theorem level_nonneg (hy : Sorted y) : 0 ≤ c.level :=
  (hy.nonneg _).trans c.small

theorem level_pos (hy : ∀ i, 0 < y i) : 0 < c.level :=
  (hy _).trans_le c.small

theorem big (hy : Sorted y) (i : Fin p) (hi : i.val < c.index) :
    c.level < y i := by
  have hh := c.inside
  let j := c.index - 1
  have hj : j < c.index := by unfold j; omega
  have hj' : j < p := (hj.trans hh).trans_le c.capacity
  have hn : j+1 = c.index := by unfold j; omega
  have he := c.first ⟨j,hj'⟩ hj
  have hd := (mean_step y hj' (show j+1 < k by omega)).mpr he
  rw [hn] at hd
  exact (hd.trans he).trans_le (hy.ordered (show i.val ≤ j by unfold j; omega))

theorem little (hy : Sorted y) (i : Fin p) (hi : c.index ≤ i.val) :
    y i ≤ c.level :=
  (hy.ordered (a:=⟨c.index,c.inside.trans_le c.capacity⟩) (b:=i) hi).trans c.small

theorem supported : Supported c.pool k := by
  intro i hi
  have := c.inside
  simp [pool,show ¬i.val < c.index by omega,not_lt.mpr hi]

theorem sorted (hy : Sorted y) : Sorted c.pool := by
  have hl := c.level_nonneg hy
  refine ⟨fun i => ?_,?_⟩
  · unfold pool
    split
    · exact hy.nonneg i
    split
    · exact hl
    exact le_rfl
  intro i j hij
  change i.val ≤ j.val at hij
  unfold pool
  split
  · next hj => rw [ite_eq_left (hij.trans_lt hj)]; exact hy.ordered hij
  split
  · next hj =>
      by_cases hi : i.val < c.index
      · rw [ite_eq_left hi]
        exact (c.big hy i hi).le
      rw [ite_eq_right hi,ite_eq_left (hij.trans_lt hj)]
  split
  · exact hy.nonneg i
  split
  · exact hl
  exact le_rfl

theorem tail_flat (hj : c.index ≤ j) :
    tail c.pool j = ((k-j:ℕ):ℝ) * c.level := by
  by_cases hh : k ≤ j
  · rw [c.supported.tail_zero hh,Nat.sub_eq_zero_of_le hh,Nat.cast_zero,zero_mul]
  have h : j ≤ k := by omega
  clear hh
  induction h using Nat.decreasingInduction with
  | self => simp [c.supported.tail_zero le_rfl]
  | of_succ j hj' ih =>
    rw [tail_cons c.pool (hj'.trans_le c.capacity),ih (by omega)]
    have he : c.pool ⟨j,hj'.trans_le c.capacity⟩ = c.level := by
      simp [pool,not_lt.mpr hj,hj']
    rw [he,show k-j = k-(j+1)+1 by omega,Nat.cast_add,Nat.cast_one]
    ring

theorem tail_before (hj : j ≤ c.index) : tail c.pool j = tail y j := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [c.tail_flat le_rfl,level,mean_mul y c.inside]
  | of_succ j hj ih =>
    have hh := (hj.trans c.inside).trans_le c.capacity
    rw [tail_cons c.pool hh,tail_cons y hh,ih]
    simp [pool,hj]

theorem total : ∑ i, c.pool i = ∑ i, y i := by
  simpa only [tail_zero] using c.tail_before (Nat.zero_le _)

theorem dominates (hs : Supported x k) (hx : Sorted x) (h : TailLE x y) :
    TailLE x c.pool := by
  intro j
  by_cases hj : j ≤ c.index
  · rw [c.tail_before hj]
    exact h j
  rw [c.tail_flat (le_of_not_ge hj)]
  by_cases hk : j < k
  · have hi := hs.average hx c.capacity (le_of_not_ge hj) hk
    rw [← mean_mul x hk]
    refine mul_le_mul_of_nonneg_left (hi.trans ?_) (by positivity)
    unfold level mean
    exact div_le_div_of_nonneg_right (h _) (by positivity)
  rw [hs.tail_zero (le_of_not_gt hk),Nat.sub_eq_zero_of_le (le_of_not_gt hk),Nat.cast_zero,
    zero_mul]

#print axioms big
#print axioms sorted
#print axioms tail_flat
#print axioms tail_before
#print axioms dominates
end Cutoff
end Phase.MemorySchedule
