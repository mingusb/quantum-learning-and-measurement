import StopBridgePooling
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

/-- Cut capacities count the levels beyond the nominal state. -/
structure Counter (p : ℕ) where
  x : Profile p
  sorted : Sorted x
  info : ℝ
  kept : ∑ i, x i ≤ info

namespace Counter

def initial (p : ℕ) : Counter p :=
  ⟨0,sorted_zero _,0,by simp⟩

variable (a : Counter p) (k : ℕ)

def cutoff (h : 0 < min p k) : Cutoff (boost a.x) (min p k) :=
  (cutoff_exists a.sorted.boost h (min_le_left _ _)).some

def next : Profile p :=
  if h : 0 < min p k then (a.cutoff k h).pool else 0

theorem next_sorted : Sorted (a.next k) := by
  unfold next
  split
  · exact Cutoff.sorted _ a.sorted.boost
  · exact sorted_zero _

theorem next_supported : Supported (a.next k) (min p k) := by
  unfold next
  split
  · exact Cutoff.supported _
  exact fun _ _ => rfl

theorem next_total (h : 0 < min p k) :
    ∑ i, a.next k i = (∑ i, a.x i) + gain a.x := by
  rw [next,dite_eq_left h,Cutoff.total,boost_total a.sorted.nonneg]

theorem next_reset (h : min p k = 0) : a.next k = 0 := by
  simp [next,h]

theorem nonneg : 0 ≤ a.info :=
  (sum_nonneg (fun i _ => a.sorted.nonneg i)).trans a.kept

def step : Counter p where
  x := a.next k
  sorted := a.next_sorted k
  info := a.info + gain a.x
  kept := by
    rcases Nat.eq_zero_or_pos (min p k) with hk|hk
    · rw [a.next_reset k hk]
      simpa using add_nonneg a.nonneg (gain_nonneg a.x)
    rw [a.next_total k hk]
    exact add_le_add_left a.kept _

theorem step_info : (a.step k).info = a.info + gain a.x := rfl

theorem step_support : Supported (a.step k).x (min p k) := a.next_supported k

@[simp] theorem step_reset : (a.step 0).x = 0 := a.next_reset _ (Nat.min_zero _)

theorem step_tail {y : Profile p} (hy : Sorted y) (hs : Supported y (min p k))
    (ht : TailLE y (boost a.x)) : TailLE y (a.step k).x := by
  change TailLE y (a.next k)
  unfold next
  split
  · exact Cutoff.dominates _ hs hy ht
  · next h =>
    have he : min p k = 0 := by omega
    exact tail_mono (fun i => (hs i (by omega)).le)

def run (ks : List ℕ) := ks.foldl Counter.step a

@[simp] theorem run_nil : a.run [] = a := rfl
@[simp] theorem run_cons (ks : List ℕ) : a.run (k::ks) = (a.step k).run ks := rfl

theorem run_append (ks ls : List ℕ) :
    a.run (ks ++ ls) = (a.run ks).run ls := List.foldl_append

theorem run_last (ks : List ℕ) :
    a.run (ks ++ [k]) = (a.run ks).step k := by
  rw [run_append]
  rfl

end Counter

def counter (p : ℕ) (ks : List ℕ) := (Counter.initial p).run ks
def precision (p : ℕ) (ks : List ℕ) : ℝ := (counter p (ks ++ [0])).info

theorem counter_last (p : ℕ) (ks : List ℕ) (k : ℕ) :
    counter p (ks ++ [k]) = (counter p ks).step k :=
  Counter.run_last _ _ _

theorem final_info (p : ℕ) (ks : List ℕ) (k : ℕ) :
    (counter p (ks ++ [k])).info = precision p ks := by
  rw [counter_last,precision,counter_last]
  rfl

#print axioms Counter.step_info
#print axioms Counter.step_tail
#print axioms Counter.next_total
#print axioms final_info
end Phase.MemorySchedule
