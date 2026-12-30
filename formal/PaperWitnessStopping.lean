import StopBridgePhaseInventory
import StopBridgeControlsGlobal

/-! A block of length one and a block of length two. Both orders are allowed. -/

noncomputable section
namespace QuantumLearning.PaperWitness.Stopping

open StopBridge StopBridge.Prices StopBridge.Prices.Labs
open StopBridge.MeasurablePolicy
open StopBridge.Circle StopBridge.Circle.Controls

set_option maxRecDepth 6000
set_option maxHeartbeats 1300000

def blocks : Multiset ℕ := {1,2}
theorem positive : Positive blocks := by simp [Positive,blocks]
theorem cap : Cap blocks 2 := by simp [Cap,blocks]
theorem weight : energy blocks = 5 := by norm_num [energy,blocks]

def tree := Classical.choose positive.tree
theorem stock : Stock blocks tree := Classical.choose_spec positive.tree

theorem strict :
    sSup (predeclared (permutations blocks)) = 5 ∧
    sSup (predeclared (permutations blocks)) < sSup (continuing (permutations blocks)) ∧
    11/2 ≤ sSup (continuing (permutations blocks)) := by
  have h := unequal positive cap (a := 1) (b := 2)
    (by simp [blocks]) (by simp [blocks]) (by decide)
  refine ⟨?_,h.1,?_⟩
  · rw [stock_eq stock,(declared tree).csSup_eq,stock.fixed_cost,weight]
  have hh := h.2.2
  rw [weight] at hh
  exact le_trans (by norm_num) hh

theorem stopping_gain : 11/2 ≤ tree.layout.value 1 := by
  have h := strict.2.2
  rw [stock_eq stock,(stopped tree).csSup_eq] at h
  exact h

theorem estimator :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ) (Y : Ω → ℝ),
      Extended.PhysicalLaw tree.layout P ∧ Calibrated P Y (ContinuousLinearMap.id ℝ ℝ) ∧
      risk P Y = 1 / tree.layout.value 1 := by
  have hv : (ContinuousLinearMap.id ℝ ℝ) 1 = 1 := rfl
  have hp : 0 < tree.layout.value 1 := lt_of_lt_of_le (by norm_num) stopping_gain
  obtain ⟨ι,_,Ω,_,w,P,Y,_,_,_,_,h,c,r⟩ := Extended.attain tree.layout hv hp
    (fun w he => by change w = 1 at he; rw [he])
  exact ⟨_,_,_,Y,h,c,r⟩

theorem optimal :
    IsLeast (risks (Extended.experiments tree.layout) (ContinuousLinearMap.id ℝ ℝ))
      (1 / tree.layout.value 1) := by
  have hn : (ContinuousLinearMap.id ℝ ℝ) ≠ 0 := by
    intro h
    have hh := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
    norm_num at hh
  obtain ⟨v,hv,_,h⟩ := Extended.precision tree.layout _ hn
  change v = 1 at hv
  subst v
  have hp : 0 < tree.layout.value 1 := lt_of_lt_of_le (by norm_num) stopping_gain
  exact (h.resolve_left (fun r => hp.ne' r.1)).2.1

theorem maxima_three :
    IsGreatest (inventory 3) (rho 3) ∧ IsGreatest (varying 3) (rhoAll 3) := maxima 3

theorem angular_control :
    sInf (achievable angular true blocks) = minimax angular true blocks :=
  Controls.equality angle_loss angular_circular angular_continuous positive

theorem gain_three : 1 < rho 3 := by
  have hx : gain (permutations blocks) ∈ inventory 3 :=
    ⟨blocks,by norm_num [blocks],positive,rfl⟩
  apply lt_of_lt_of_le _ (maxima_three.1.2 hx)
  rw [Labs.gain, strict.1, one_lt_div (by norm_num : (0:ℝ) < 5)]
  exact strict.1.symm.trans_lt strict.2.1

#print axioms positive
#print axioms cap
#print axioms weight
#print axioms stock
#print axioms strict
#print axioms stopping_gain
#print axioms estimator
#print axioms optimal
#print axioms maxima_three
#print axioms angular_control
#print axioms gain_three

end QuantumLearning.PaperWitness.Stopping
