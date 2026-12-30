import ReceiverSkyAverages

/-!
# A position-dependent readout is a stochastic map on the three regions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory

variable {r v w : ℝ} {S T : Set ℂ} {q : ℂ → Pointer → ℝ}

lemma split_read (hs : MeasurableSet S) (ht : MeasurableSet T) (hi : S ⊆ impact r)
    (hv : Grain.fraction r S = v) (hw : Grain.fraction r (S \ T) = w)
    (hp : 0 < w) (hu : w < v) (j : Pointer)
    (hf : IntegrableOn (fun z => q z j) S) :
    (1-w/v)*readAverage r (S ∩ T) q j + (w/v)*readAverage r (S \ T) q j =
      readAverage r S q j := by
  have h : S \ T = S \ (S ∩ T) := by ext z; simp only [Set.mem_sdiff,mem_inter_iff]; tauto
  have hd := setIntegral_sdiff (hs.inter ht) hf inter_subset_left
  rw [← h] at hd
  unfold readAverage
  rw [common_mass hs ht hi hv hw,hw,hv,hd,sub_div]
  exact area_weights hp hu _ _

def part (S : Bool → Set ℂ) : Pointer → Set ℂ
  | none => S true ∩ S false
  | some i => S i \ S (!i)

lemma part_good {U : Bool → Set ℂ} (hs : ∀ i, MeasurableSet (U i) ∧ U i ⊆ impact r)
    (hv : ∀ i, Grain.fraction r (U i) = v) (hw : ∀ i, Grain.fraction r (U i \ U (!i)) = w)
    (hp : 0 < w) (hu : w < v) (j : Pointer) :
    MeasurableSet (part U j) ∧ part U j ⊆ impact r ∧ 0 < Grain.fraction r (part U j) := by
  cases j with
  | none =>
    refine ⟨(hs true).1.inter (hs false).1,inter_subset_left.trans (hs true).2,?_⟩
    rw [part,common_mass (hs true).1 (hs false).1 (hs true).2 (hv true) (hw true)]
    exact sub_pos.mpr hu
  | some i =>
    refine ⟨(hs i).1.diff (hs (!i)).1,sdiff_subset.trans (hs i).2,?_⟩
    rwa [part,hw]

theorem averaged_readout {U : Bool → Set ℂ}
    (hs : ∀ i, MeasurableSet (U i) ∧ U i ⊆ impact r)
    (hv : ∀ i, Grain.fraction r (U i) = v) (hw : ∀ i, Grain.fraction r (U i \ U (!i)) = w)
    (hp : 0 < w) (hu : w < v)
    (hi : ∀ j, IntegrableOn (fun z => q z j) (impact r)) (i : Bool) (j : Pointer) :
    ∑ t, symbol (w/v) i t * readAverage r (part U t) q j =
      readAverage r (U i) q j := by
  have h := split_read (q:=q) (hs i).1 (hs (!i)).1 (hs i).2 (hv i) (hw i) hp hu j
    ((hi j).mono_set (hs i).2)
  rw [Fintype.sum_option,Fintype.sum_bool]
  cases i
  · rw [Set.inter_comm (U false) (U (!false))] at h
    simpa [symbol,part] using h
  simpa [symbol,part] using h

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.split_read
#print axioms QuantumLearning.Receiver.Decision.Sky.part_good
#print axioms QuantumLearning.Receiver.Decision.Sky.averaged_readout
