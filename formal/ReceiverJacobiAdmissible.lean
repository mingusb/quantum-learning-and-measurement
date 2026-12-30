import ReceiverJacobiMagnitudes

/-!
# One common change at shared endpoints and the residual error allowance
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


variable {v : ℝ}

theorem shared_points (fs : List Frame) (h : shared fs = true) :
    consistent (series v fs) := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    cases fs with
    | nil => exact .singleton _
    | cons g fs =>
      simp only [shared,Bool.and_eq_true,decide_eq_true_eq] at h
      refine List.IsChain.cons_cons ?_ (ih h.2)
      change f.c.x = g.a.x ∧ f.c.change = g.a.change
      simp only [Mark.change,Mark.err,h.1.1,h.1.2,and_self]

theorem accepted_point (t : Mark) (ht : t ∈ marks) :
    within (allowance (224267/10^10)) t.change := by
  have hh := (all_close t ht).2
  rw [centeredSize,div_lt_iff₀ reference_pos] at hh
  change removed t ≤ _
  rw [allowance,le_div_iff₀ (by norm_num)]
  linarith only [hh]

theorem allowed (hv : 0 < v) (hu : v ≤ 991/1000) :
    Allowed (224267/10^10) (atlas v) := by
  refine ⟨selected_group v,?_,?_,?_⟩
  · have hh := congrArg List.flatten (selected_group v)
    change ((atlas v).map (List.map Sample.old)).flatten = selected.flatten at hh
    rw [← List.map_flatten,selected_inputs] at hh
    exact hh
  · rw [atlas,flat,split_flat]
    intro p hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
    have hm (t : Mark) (ha : t ∈ f.list) :=
      accepted_point t (List.mem_flatMap.mpr ⟨f,hf,ha⟩)
    exact ⟨hm _ (by simp [Frame.list]),hm _ (by simp [Frame.list]),
      hm _ (by simp [Frame.list]),hv,hu⟩
  · rw [atlas,flat,split_flat]
    exact shared_points _ shared_all

end QuantumLearning.Receiver.Robust.Jacobi

#print axioms QuantumLearning.Receiver.Robust.Jacobi.shared_points
#print axioms QuantumLearning.Receiver.Robust.Jacobi.accepted_point
#print axioms QuantumLearning.Receiver.Robust.Jacobi.allowed

