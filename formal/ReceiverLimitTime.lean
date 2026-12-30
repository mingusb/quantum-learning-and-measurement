import ReceiverLimitExample

/-!
# The two copies of each shared endpoint carry the same perturbed tide
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def consistent (ys : List Sample) :=
  ys.IsChain fun v u => v.old.c = u.old.a ∧ v.c = u.a

variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

theorem equal_endpoints (δ : ℝ) (ht : tied ps = true) : consistent (field δ ps) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    cases ps with
    | nil => exact .singleton _
    | cons q ps =>
      rw [tied] at ht
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
      refine List.IsChain.cons_cons ?_ (ih ht.2)
      change p.c.x = q.a.x ∧ p.c.change δ = q.a.change δ
      refine ⟨ht.1.1.1,?_⟩
      simp only [Tick.change,Tick.pm,ht.1.1.2,ht.1.2]

theorem regroup (ys : List Pulse) :
    [ys.take 46, (ys.drop 46).take 38, (ys.drop 84).take 33,
      (ys.drop 117).take 37, ys.drop 154].flatten = ys := by
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
  rw [show ys.drop 154 = (ys.drop 117).drop 37 by rw [List.drop_drop],
    List.take_append_drop,
    show ys.drop 117 = (ys.drop 84).drop 33 by rw [List.drop_drop],
    List.take_append_drop,
    show ys.drop 84 = (ys.drop 46).drop 38 by rw [List.drop_drop],
    List.take_append_drop,List.take_append_drop]

theorem parts_flat : parts.flatten = points := regroup _

theorem parts_plan (δ : ℝ) : grouped (applied δ parts) = selected := by
  apply same_groups
  · have he : (grouped (applied δ parts)).flatten = old (applied δ parts).flatten :=
      List.map_flatten.symm
    rw [he,flat_field,parts_flat,field_old,point_old,selected_inputs]
  · rw [grouped_lengths,selected_lengths]
    simpa only [applied,field,List.map_map,Function.comp_def,List.length_map] using! point_boundaries

theorem example_legal (hd : 0 ≤ δ) :
    consistent (field δ points) ∧ old (field δ points) = template ∧
    permitted (allowance δ) (field δ points) :=
  ⟨equal_endpoints δ point_tied,(field_old _ _).trans point_old,
    legal_wave hd (valid_small point_valid)⟩

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.equal_endpoints
#print axioms QuantumLearning.Receiver.Robust.regroup
#print axioms QuantumLearning.Receiver.Robust.parts_flat
#print axioms QuantumLearning.Receiver.Robust.parts_plan
#print axioms QuantumLearning.Receiver.Robust.example_legal

