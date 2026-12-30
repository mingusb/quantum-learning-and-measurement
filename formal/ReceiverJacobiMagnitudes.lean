import ReceiverJacobiChecks

/-!
# Dimensionless sizes of the changed and centered field samples
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


def raw (t : Mark) := Real.sqrt (t.d.power : ℝ)
def removed (t : Mark) := Real.sqrt (t.change.1^2 + t.change.2^2)
def centeredSize (t : Mark) := 1200 * removed t / reference
def rawSize (t : Mark) := 1200 * raw t / reference

theorem centered_eq (t : Mark) : (1200*removed t)^2 = t.err.power := by
  rw [mul_pow,removed,Real.sq_sqrt (by positivity),Point.power_eq,Mark.change]
  dsimp only
  ring

theorem raw_eq (t : Mark) : (1200*raw t)^2 = 1200^2*(t.d.power:ℝ) := by
  rw [mul_pow,raw,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem scaled_bound {x y c k : ℝ} (hk : 0 < k) (hc : 0 ≤ c)
    (hp : x^2 = y) (h : y*k^2 < (c * lowScale)^2) :
    x / reference < c/k := by
  rw [div_lt_div_iff₀ reference_pos hk]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left scale_bounds.1 hc)
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rwa [mul_pow x k,hp]

theorem scaled_high {x y c k : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hp : x^2 = y) (h : (c * highScale)^2 < y*k^2) :
    c/k < x / reference := by
  rw [div_lt_div_iff₀ hk reference_pos]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left scale_bounds.2 hc) ?_
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rwa [mul_pow x k,hp]

theorem all_close (t : Mark) (ht : t ∈ marks) :
    rawSize t < 928978/10^9 ∧ centeredSize t < 224267/10^10 := by
  have h := List.all_eq_true.mp close_all t ht
  simp only [Mark.close,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨scaled_bound (by norm_num) (by norm_num) (raw_eq t) ?_,
    scaled_bound (by norm_num) (by norm_num) (centered_eq t) ?_⟩
  · exact_mod_cast h.1
  · exact_mod_cast h.2

theorem raw_peak : ∃ t ∈ marks, 928977/10^9 < rawSize t := by
  obtain ⟨t,ht,h⟩ := List.any_eq_true.mp wide_some
  simp only [Mark.wide,decide_eq_true_eq] at h
  refine ⟨t,ht,scaled_high (by norm_num) (by norm_num)
    (by unfold raw; positivity) (raw_eq t) ?_⟩
  exact_mod_cast h

theorem centered_peak : ∃ t ∈ marks, 224266/10^10 < centeredSize t := by
  obtain ⟨t,ht,h⟩ := List.any_eq_true.mp high_some
  simp only [Mark.high,decide_eq_true_eq] at h
  refine ⟨t,ht,scaled_high (by norm_num) (by norm_num)
    (by unfold removed; positivity) (centered_eq t) ?_⟩
  exact_mod_cast h

end QuantumLearning.Receiver.Robust.Jacobi

#print axioms QuantumLearning.Receiver.Robust.Jacobi.centered_eq
#print axioms QuantumLearning.Receiver.Robust.Jacobi.raw_eq
#print axioms QuantumLearning.Receiver.Robust.Jacobi.scaled_bound
#print axioms QuantumLearning.Receiver.Robust.Jacobi.scaled_high
#print axioms QuantumLearning.Receiver.Robust.Jacobi.all_close
#print axioms QuantumLearning.Receiver.Robust.Jacobi.raw_peak
#print axioms QuantumLearning.Receiver.Robust.Jacobi.centered_peak

