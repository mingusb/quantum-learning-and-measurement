import KerrTurning

/-!
# The first outer root is simple and every continuous real orbit stays outside it
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {l : ℝ}

theorem simple_turn (h : incoming l) :
    radial spin 1 l 0 (turn l) = 0 ∧
    HasDerivAt (radial spin 1 l 0) (2*turn l*(turn l-inner l)) (turn l) ∧
    0 < 2*turn l*(turn l-inner l) := by
  obtain ⟨hi,_,ht,_⟩ := roots_order h
  have ht' : 0 < turn l := by linarith
  have hl : 0 < turn l-inner l := by linarith
  refine ⟨?_,?_,by positivity⟩
  · rw [root_factor h]; ring
  · rw [funext (root_factor h)]
    have d := hasDerivAt_id' (turn l)
    simpa using! (((d.const_mul 2).mul (d.sub_const (turn l))).mul (d.sub_const (inner l)))

theorem exterior_allowed (h : incoming l) {r : ℝ} (hr : turn l < r) :
    0 < radial spin 1 l 0 r := by
  obtain ⟨hi,_,ht,_⟩ := roots_order h
  have h₁ : 0 < r := by linarith
  have h₂ := sub_pos.mpr hr
  have h₃ : 0 < r-inner l := by linarith
  rw [root_factor h]
  positivity

theorem no_infall (h : incoming l) {r : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hs : r 0 = start) (hc : ContinuousOn r (Icc 0 t))
    (ha : ∀ z ∈ Icc 0 t, horizon spin ≤ r z → 0 ≤ radial spin 1 l 0 (r z)) :
    turn l ≤ r t := by
  obtain ⟨hi,_,hb,ht₀⟩ := roots_order h
  by_contra! hh
  let x := (max 3 (r t) + turn l)/2
  have hmax : max 3 (r t) < turn l := max_lt (by linarith) hh
  have hl : max 3 (r t) < x := by unfold x; linarith
  have hu : x < turn l := by unfold x; linarith
  have hx := (le_max_left _ _).trans_lt hl
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' ht hc
    (show x ∈ Icc (r t) (r 0) from
      ⟨((le_max_right _ _).trans_lt hl).le, by rw [hs]; exact (hu.trans ht₀).le⟩)
  have pos : horizon spin ≤ r z := by rw [he]; linarith [(horizon_bounds spin).2]
  have nz := ha z hz pos
  rw [he,root_factor h] at nz
  exact not_lt.mpr nz (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hu)) (sub_pos.mpr (hi.trans hx)))

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.simple_turn
#print axioms QuantumLearning.Tidal.Flow.exterior_allowed
#print axioms QuantumLearning.Tidal.Flow.no_infall

