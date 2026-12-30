import ResetBridgeFiniteWorst
import ResetBridgeFiniteRowsA
import ResetBridgeFiniteRowsB
import ResetBridgeFiniteRowsC
import ResetBridgeFiniteRowsD
import ResetBridgeFiniteRowsE
import ResetBridgeFiniteRowsF

/-!
# The worst finite-angle discrepancy over all 402 settings
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def tested := sampleA ++ sampleB ++ sampleC ++ sampleD ++ sampleE ++ sampleF

theorem size : tested.length = 402 := by
  simp only [tested,List.length_append,checkedA.1,checkedB.1,checkedC.1,
    checkedD.1,checkedE.1,checkedF.1]

theorem validated {w : Row} (h : w ∈ tested) : pass w = true := by
  have hs : tested.all pass = true := by
    simp only [tested,List.all_append,checkedA.2,checkedB.2,checkedC.2,checkedD.2,checkedE.2,checkedF.2]
    rfl
  exact List.all_eq_true.mp hs w h

theorem reported_bounds {w : Row} (h : w ∈ tested) :
    Domain probe (prob w) (stop w) ∧
    |limitValue w - atScale w.reportedLimit| ≤ 0.0000000000000006 ∧
    |directValue w - atScale w.reportedDirect| ≤ 0.0000000000000012 ∧
    savedGap w < 0.0000000237 ∧ discrepancy w < 0.0000000237 := by
  obtain ⟨h₀,h₁,h₂,h₃,_,h₄⟩ := agreement w (validated h)
  exact ⟨h₀,h₁,h₂,h₃.trans_lt (by norm_num),h₄.trans_lt (by norm_num)⟩

theorem sharpest_row :
    ∃ w ∈ tested, prob w = 0.28 ∧ stop w = 0 ∧
      savedGap w = 0.000000023683058300 ∧
      0.000000023683059136 ≤ discrepancy w ∧ discrepancy w ≤ 0.000000023683059170 ∧
      ∀ v ∈ tested, savedGap v ≤ savedGap w ∧ discrepancy v ≤ discrepancy w ∧
        (discrepancy v = discrepancy w → prob v = 0.28 ∧ stop v = 0) := by
  obtain ⟨w,hw,hx⟩ := List.any_eq_true.mp contains_peak
  have hm : w ∈ tested := by
    simp only [tested,List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr hw))))
  have hz := validated hm
  obtain ⟨⟨hp,ht⟩,hs,h₁,h₂⟩ := exact_peak w hz hx
  refine ⟨w,hm,hp,ht,hs,h₁,h₂,?_⟩
  intro v hv
  refine ⟨(agreement v (validated hv)).2.2.2.1.trans_eq hs.symm,
    maximal w v hz (validated hv) hx,?_⟩
  intro he
  change distinguished v
  by_contra hn
  linarith only [away v (validated hv) hn,h₁,he]

end QuantumLearning.GatePair.Three.FiniteTest

#print axioms QuantumLearning.GatePair.Three.FiniteTest.size
#print axioms QuantumLearning.GatePair.Three.FiniteTest.validated
#print axioms QuantumLearning.GatePair.Three.FiniteTest.reported_bounds
#print axioms QuantumLearning.GatePair.Three.FiniteTest.sharpest_row

