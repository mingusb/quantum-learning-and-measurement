import StopHullScan

/-!
# The scan constructs a normalized supporting graph

During recursion the charge to the left of the current endpoint equals
1 - H. Each strict slope increase occurs at an endpoint on the graph.
The selected vertex and the first slope give the reported value.
-/

namespace QuantumLearning.StopHull

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A B : ℕ → K} {i j : ℕ} {xs : List ℕ} {H : K} {f : Fit K}

structure Scanned (A B : ℕ → K) (j : ℕ) (H : K) (xs : List ℕ) (f : Fit K) : Prop where
  positive : ∀ k, 0 < f.slope k
  ordered : Monotone f.slope
  bounded : ∀ t, front A j H < t → Rises A B j t xs → ∀ k, f.slope k < t
  paid : charge A f.slope j = 1 - H
  endpoint : B j + price A f.slope j = f.value
  contact : ∀ k, 0 < k → k < j → f.slope (k - 1) < f.slope k →
    B k + price A f.slope k = f.value
  below : ∀ k ∈ j :: xs, B k + price A f.slope k ≤ f.value
  vertex : f.vertex ∈ j :: xs
  formula : f.value = B f.vertex + f.slope 0 * A f.vertex

theorem flat_spec (h₀ : A 0 = 0) (hh : H < 1) (hc : Chain A B j xs)
    (hprev : ∀ i ys, xs = i :: ys → edge A B i j ≤ front A j H) :
    Scanned A B j H xs (flat A B j H) := by
  have hj := hc.head.2
  refine ⟨fun _ => front_pos hj hh, monotone_const, fun _ ht _ _ => ht, ?_, ?_, ?_, ?_,
    List.mem_cons_self, rfl⟩
  · rw [flat, charge_const h₀, front]
    exact div_div_cancel₀ hj.ne'
  · rw [flat, price_const h₀]
  · intro k _ _ hk
    exact (lt_irrefl _ hk).elim
  · intro k hk
    rw [flat,price_const h₀]
    exact hc.line_max hprev k hk

theorem extend_spec (hc : Chain A B j (i :: xs)) (hh : H < 1)
    (ht : front A j H < edge A B i j)
    (hp : Scanned A B i (spent A i j H (edge A B i j)) xs f) :
    Scanned A B j H (i :: xs) (f.extend i (edge A B i j)) := by
  obtain ⟨_,_,hij,hw,hr,hc'⟩ := hc
  obtain ⟨hi,hi'⟩ := hc'.head
  obtain ⟨he,_,_,hd⟩ := advance hi' hw hh ht
  have hl := hp.bounded _ (hd.trans ht) hr
  let t := edge A B i j
  have hend : B j + price A (join f.slope i t) j = f.value := by
    rw [price_join _ _ _ hij.le]
    have hd' : t * (A j - A i) = B i - B j := div_mul_cancel₀ _ (sub_pos.mpr hw).ne'
    linarith only [hd',hp.endpoint]
  refine ⟨?_, join_ordered hp.ordered (fun k => (hl k).le) i, ?_, ?_, hend, ?_, ?_,
    List.mem_cons_of_mem j hp.vertex, ?_⟩
  · intro k
    simp only [Fit.extend,join]
    split
    · exact hp.positive k
    · exact he
  · intro r _ hr' k
    have ht' : t < r := hr'
    simp only [Fit.extend,join]
    split
    · exact (hl k).trans ht'
    · exact ht'
  · rw [Fit.extend,charge_join _ _ _ hij.le,hp.paid,spent]
    ring
  · intro k hk _ hs
    change join f.slope i t (k - 1) < join f.slope i t k at hs
    change B k + price A (join f.slope i t) k = f.value
    rcases lt_trichotomy k i with hki | rfl | hik
    · rw [price_before _ _ _ hki.le]
      rw [join, join, ite_eq_left hki, ite_eq_left (by omega : k - 1 < i)] at hs
      exact hp.contact k hk hki hs
    · rw [price_before _ _ _ (le_refl k)]
      exact hp.endpoint
    · rw [join, join, ite_eq_right (not_lt.mpr hik.le),
        ite_eq_right (by omega : ¬ k - 1 < i)] at hs
      exact (lt_irrefl _ hs).elim
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hm
    · exact hend.le
    have hki : k ≤ i := by
      rcases List.mem_cons.mp hm with rfl | h'
      · exact le_rfl
      exact (hc'.mem h').1.le
    rw [Fit.extend,price_before _ _ _ hki]
    exact hp.below k hm
  · simp only [Fit.extend,join,ite_eq_left hi]
    exact hp.formula

theorem scan_spec (h₀ : A 0 = 0) (hh : H < 1) (hc : Chain A B j xs) :
    Scanned A B j H xs (scan A B j H xs) := by
  induction xs generalizing j H with
  | nil => exact flat_spec h₀ hh hc (by simp)
  | cons i xs ih =>
    rw [scan]
    dsimp only
    split
    next ht =>
      have hc' : Chain A B i xs := hc.tail
      have hh' := (advance hc'.head.2 hc.2.2.2.1 hh ht).2.2.1
      exact extend_spec hc hh ht (ih hh' hc')
    next ht =>
      apply flat_spec h₀ hh hc
      intro k ys he
      cases he
      exact not_lt.mp ht

#print axioms flat_spec
#print axioms extend_spec
#print axioms scan_spec

end QuantumLearning.StopHull
