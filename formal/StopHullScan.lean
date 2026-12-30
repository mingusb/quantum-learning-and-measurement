import StopHullBuild
import StopHullSlope

/-!
# Scanning the hull from its rightmost vertex

The state H is the reciprocal-slope charge to the right of vertex j.
The candidate first slope is A j / (1 - H). Each traversed edge lowers
it strictly and keeps H below one.
-/

namespace QuantumLearning.StopHull

structure Fit (K : Type*) where
  value : K
  slope : ℕ → K
  vertex : ℕ

variable {K : Type*} [Field K]
  {A B : ℕ → K} {i j k : ℕ} {xs : List ℕ} {H t : K}

def front (A : ℕ → K) (j : ℕ) (H : K) := A j / (1 - H)

def spent (A : ℕ → K) (i j : ℕ) (H t : K) := H + (A j - A i) / t

def flat (A B : ℕ → K) (j : ℕ) (H : K) : Fit K :=
  ⟨B j + front A j H * A j, fun _ => front A j H, j⟩

def Fit.extend (f : Fit K) (i : ℕ) (t : K) : Fit K :=
  ⟨f.value, join f.slope i t, f.vertex⟩

variable [LinearOrder K]

def scan (A B : ℕ → K) (j : ℕ) (H : K) : List ℕ → Fit K
  | [] => flat A B j H
  | i :: xs =>
    let t := edge A B i j
    if front A j H < t then
      (scan A B i (spent A i j H t) xs).extend i t
    else flat A B j H

def scanVisits (A B : ℕ → K) (j : ℕ) (H : K) : List ℕ → ℕ
  | [] => 1
  | i :: xs =>
    let t := edge A B i j
    if front A j H < t then scanVisits A B i (spent A i j H t) xs + 1 else 1

theorem scan_cost (A B : ℕ → K) (j : ℕ) (H : K) (xs : List ℕ) :
    scanVisits A B j H xs ≤ xs.length + 1 := by
  induction xs generalizing j H with
  | nil => simp [scanVisits]
  | cons i xs ih =>
    rw [scanVisits, List.length_cons]
    dsimp only
    split
    · exact Nat.succ_le_succ (ih _ _)
    · omega

theorem total_visits {n : ℕ} (he : hull A B n = j :: xs) :
    buildVisits A B n + scanVisits A B j 0 xs ≤ 2 * n := by
  have h := build_cost A B n
  rw [he,List.length_cons] at h
  exact (Nat.add_le_add_left (scan_cost A B j 0 xs) _).trans h

variable [IsStrictOrderedRing K]

theorem front_pos (hj : 0 < A j) (hh : H < 1) : 0 < front A j H :=
  div_pos hj (sub_pos.mpr hh)

theorem advance (hi : 0 < A i) (hij : A i < A j) (hh : H < 1)
    (ht : front A j H < t) :
    0 < t ∧ H < spent A i j H t ∧ spent A i j H t < 1 ∧
      front A i (spent A i j H t) < front A j H := by
  have hg := front_pos (hi.trans hij) hh
  have hp := hg.trans ht
  have he : front A j H * (1 - H) = A j := div_mul_cancel₀ _ (sub_pos.mpr hh).ne'
  have hv : (A j - A i) / t * front A j H < A j - A i := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
    exact mul_lt_mul_of_pos_left ht (sub_pos.mpr hij)
  have hd : A i < front A j H * (1 - spent A i j H t) := by
    unfold spent
    linarith only [he,hv]
  have hs : 0 < 1 - spent A i j H t := pos_of_mul_pos_right (hi.trans hd) hg.le
  exact ⟨hp, lt_add_of_pos_right _ (div_pos (sub_pos.mpr hij) hp),
    sub_pos.mp hs, (div_lt_iff₀ hs).mpr hd⟩

theorem Chain.line_max (h : Chain A B j xs)
    (hprev : ∀ i ys, xs = i :: ys → edge A B i j ≤ t) :
    ∀ k ∈ j :: xs, line A B t k ≤ line A B t j := by
  induction xs generalizing j with
  | nil =>
    intro k hk
    rw [List.mem_singleton.mp hk]
  | cons i xs ih =>
    obtain ⟨_,_,_,hw,hr,hc⟩ := h
    have hs := hprev i xs rfl
    have hp : ∀ u ys, xs = u :: ys → edge A B u i ≤ t := by
      rintro u ys rfl
      exact le_trans (le_of_lt hr) hs
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hm
    · exact le_rfl
    exact (ih hc hp k hm).trans ((edge_le hw).mp hs)

#print axioms scan_cost
#print axioms total_visits
#print axioms front_pos
#print axioms advance
#print axioms Chain.line_max

end QuantumLearning.StopHull
