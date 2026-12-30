import ReceiverJacobiAdmissible
import ReceiverJacobiSlope

/-!
# The nominal sign weights do not need to change
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


def source := atlas (99/100)
def optimal (w : Fit) :=
  Window storeFit.center storedRadius w ∧
  (∀ u, planValue w selected ≤ planValue u selected) ∧
  best Stored location = planValue w selected

theorem choose_fit : ∃ w, optimal w := by
  obtain ⟨w,hw,hm,_,_,_,_,he⟩ := stored_exact
  exact ⟨w,hw.closed,hm,he⟩

theorem source_ok : Allowed (224267/10^10) source :=
  allowed (by norm_num) (by norm_num)

theorem transmit_const {ps : List Sample} (h : ∀ p ∈ ps, p.v = 99/100) :
    transmission ps = visibility ps.length := by
  induction ps with
  | nil => simp [transmission,visibility]
  | cons p ps ih =>
    have hv := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [transmission,List.map_cons,List.prod_cons,h p List.mem_cons_self,← transmission,hv]
    rw [List.length_cons,visibility,visibility,pow_succ']

theorem standard (ps : List Sample) (hp : ps ∈ source) :
    ∀ p ∈ ps, p.v = 99/100 := by
  obtain ⟨fs,_,rfl⟩ := List.mem_map.mp hp
  intro p h
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem weights (w : Fit) (ps : List Sample) (hp : ps ∈ source) :
    coeff w ps = original w ps := by
  rw [coeff,ratio,transmit_const (standard ps hp),div_self (base_pos _).ne',div_one]

theorem fixed_noise (w : Fit) : noise w source = planValue w selected := by
  rw [← source_ok.order,noise,planValue,grouped,List.map_map]
  congr 1
  apply List.map_congr_left
  intro ps hp
  rw [weights w ps hp,Function.comp_apply,original,old_length]

end QuantumLearning.Receiver.Robust.Jacobi

#print axioms QuantumLearning.Receiver.Robust.Jacobi.choose_fit
#print axioms QuantumLearning.Receiver.Robust.Jacobi.source_ok
#print axioms QuantumLearning.Receiver.Robust.Jacobi.transmit_const
#print axioms QuantumLearning.Receiver.Robust.Jacobi.standard
#print axioms QuantumLearning.Receiver.Robust.Jacobi.weights
#print axioms QuantumLearning.Receiver.Robust.Jacobi.fixed_noise

