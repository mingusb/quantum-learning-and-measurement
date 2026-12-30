import ReceiverStabilityReport

/-!
# The same panel boundaries after changing the waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

theorem old_length (ps : List Sample) : (old ps).length = ps.length := List.length_map Sample.old

theorem grouped_lengths (gs : List (List Sample)) :
    (grouped gs).map List.length = gs.map List.length := by
  simp [grouped,Function.comp_def,old_length]

theorem lift_partition {ys : List (List Panel)} (h : old ps = ys.flatten) :
    ∃ gs, gs.flatten = ps ∧ grouped gs = ys := by
  induction ys generalizing ps with
  | nil =>
    have hp : ps = [] := List.map_eq_nil_iff.mp h
    exact ⟨[],hp.symm,rfl⟩
  | cons y ys ih =>
    obtain ⟨v,w,hp,hy,hw⟩ := List.map_eq_append_iff.mp h
    obtain ⟨gs,hg,hh⟩ := ih hw
    refine ⟨v::gs,by rw [List.flatten_cons,hg,← hp],?_⟩
    change old v :: grouped gs = y :: ys
    rw [hh,show old v = y from hy]

theorem selected_groups (h : old ps = template) :
    ∃ gs, gs.flatten = ps ∧ grouped gs = selected :=
  lift_partition (h.trans selected_inputs.symm)

theorem selected_sizes (h : grouped gs = selected) :
    gs.map List.length = [46,38,33,37,46] := by
  rw [← grouped_lengths,h,selected_lengths]

theorem total_length (h : old ps = template) : ps.length = 200 := by
  obtain ⟨gs,rfl,hg⟩ := selected_groups h
  rw [List.length_flatten,selected_sizes hg]
  rfl

theorem permissible_block (h : permitted ε gs.flatten) (hp : ps ∈ gs) : permitted ε ps :=
  fun p hh => h p (List.mem_flatten.mpr ⟨ps,hp,hh⟩)

theorem block_length (hg : grouped gs = selected) (hp : ps ∈ gs) : 33 ≤ ps.length := by
  have h : ps.length ∈ gs.map List.length := List.mem_map.mpr ⟨ps,hp,rfl⟩
  rw [selected_sizes hg] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.old_length
#print axioms QuantumLearning.Receiver.Robust.grouped_lengths
#print axioms QuantumLearning.Receiver.Robust.lift_partition
#print axioms QuantumLearning.Receiver.Robust.selected_groups
#print axioms QuantumLearning.Receiver.Robust.selected_sizes
#print axioms QuantumLearning.Receiver.Robust.total_length
#print axioms QuantumLearning.Receiver.Robust.permissible_block
#print axioms QuantumLearning.Receiver.Robust.block_length

