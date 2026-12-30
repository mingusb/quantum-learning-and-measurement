import ReceiverDecisionSchedule
import ReceiverDecisionKeptLottery

/-!
# Changing only the readout when the sign is unknown
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

theorem one_schedule (N : Submodule ℝ (Tape Index)) :
    ∃ (u : Index → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ N,
      (observe hu M).law x false = (1+Real.sin (separation earth N))/2 ∧
      (observe hu M).law (x+earth) true = (1+Real.sin (separation earth N))/2 ∧
      (observe hu dark).law x true = 0 ∧
      (observe hu dark).law (x+earth) true = Real.sin (separation earth N)^2 ∧
      (observe hu dark).law (x-earth) true = Real.sin (separation earth N)^2 := by
  obtain ⟨L,hN,he⟩ := choose_phase earth N
  obtain ⟨u,hu,hq⟩ := decompose_phase L
  obtain ⟨hl,hr⟩ := angle_range earth N
  obtain ⟨hv,ha⟩ := exact_pair hl hr
  obtain ⟨M,hm⟩ := achieve L hN he _ hv ha.le
  have eq : (observe hu M).law = (coherent L M).law := by
    rw [observe_law]
    funext x
    change outcome (implement M) (rotated (phase_sum u x)) = prob M (L.eval x)
    rw [implemented,hq]
  refine ⟨u,hu,M,fun x hx => ?_⟩
  rw [eq,show (coherent L M).law x = _ from congrArg Prod.fst (hm x hx),
    show (coherent L M).law (x+earth) = _ from congrArg Prod.snd (hm x hx),
    observe_law]
  simp [binary,dark_reading,← hq,sub_eq_add_neg,hN x hx,he]

theorem optimal_both (N : Submodule ℝ (Tape Index)) :
    ∃ (u : Index → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ N, average_success (observe hu M) earth x = (1+Real.sin (separation earth N))/2 ∧
        either_sign (observe hu dark) earth x = signOdds earth N ∧
        random_sign (observe hu dark) earth x = signOdds earth N ∧
        (observe hu dark).law x true = 0 := by
  obtain ⟨u,hu,M,h⟩ := one_schedule N
  refine ⟨u,hu,M,fun x hx => ?_⟩
  obtain ⟨h0,h1,hd,hp,hm⟩ := h x hx
  have htotal := ((observe hu dark).normalized x).2
  rw [Fintype.sum_bool,hd,zero_add] at htotal
  simp only [either_sign,random_sign,average_success,h0,h1,htotal,← sub_eq_add_neg,hp,hm,
    min_self,signOdds,hd]
  constructor
  · ring
  exact ⟨True.intro,by ring,True.intro⟩

end QuantumLearning.Receiver.Decision.Confined

#print axioms QuantumLearning.Receiver.Decision.Confined.one_schedule
#print axioms QuantumLearning.Receiver.Decision.Confined.optimal_both

