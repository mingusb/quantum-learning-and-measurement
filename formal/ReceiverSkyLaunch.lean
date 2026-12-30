import ReceiverSkyBudget

/-!
# The exact success ceiling for every measurable division of the impact disk
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory

variable {S T D : Set ℂ} {r v w : ℝ}

def accuracy (r v : ℝ) (S T D : Set ℂ) :=
  (Grain.fraction r (D ∩ S) + Grain.fraction r (T \ D))/(2*v)

lemma partition_difference (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hd : MeasurableSet D) (hsr : S ⊆ impact r) (htr : T ⊆ impact r) :
    Grain.fraction r (D ∩ S) - Grain.fraction r (D ∩ T) =
      Grain.fraction r ((D ∩ S) \ T) - Grain.fraction r ((D ∩ T) \ S) := by
  rw [fraction_inter (hd.inter hs) ht (inter_subset_right.trans hsr),
    fraction_inter (hd.inter ht) hs (inter_subset_right.trans htr)]
  have he : T ∩ (D ∩ S) = S ∩ (D ∩ T) := by
    ext x
    simp only [mem_inter_iff]
    tauto
  rw [he]
  ring

lemma decision_split (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hd : MeasurableSet D) (hsr : S ⊆ impact r) (htr : T ⊆ impact r)
    (hv : Grain.fraction r T = v) :
    accuracy r v S T D =
      (v + (Grain.fraction r ((D ∩ S) \ T) - Grain.fraction r ((D ∩ T) \ S)))/(2*v) := by
  rw [← partition_difference hs ht hd hsr htr,accuracy,fraction_inter ht hd htr,hv]
  ring

lemma decision_ceiling (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hd : MeasurableSet D) (hsr : S ⊆ impact r) (htr : T ⊆ impact r)
    (hv : Grain.fraction r T = v) (hw : Grain.fraction r (S \ T) = w)
    (hp : 0 < v) :
    accuracy r v S T D ≤ (1+w/v)/2 := by
  have hsub : (D ∩ S) \ T ⊆ S \ T := fun _ h => ⟨h.1.2,h.2⟩
  have hpart := (fraction_mono hsub (sdiff_subset.trans hsr)).trans_eq hw
  have h0 : 0 ≤ Grain.fraction r ((D ∩ T) \ S) :=
    div_nonneg measureReal_nonneg measureReal_nonneg
  rw [decision_split hs ht hd hsr htr hv,show (1+w/v)/2 = (v+w)/(2*v) by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma decision_exact (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hd : MeasurableSet D) (hsr : S ⊆ impact r) (htr : T ⊆ impact r)
    (hv : Grain.fraction r T = v) (hw : Grain.fraction r (S \ T) = w)
    (hp : 0 < v) (h1 : S \ T ⊆ D) (h2 : T \ S ⊆ Dᶜ) :
    accuracy r v S T D = (1+w/v)/2 := by
  have ha : (D ∩ S) \ T = S \ T :=
    Set.Subset.antisymm (fun _ h => ⟨h.1.2,h.2⟩) (fun _ h => ⟨⟨h1 h,h.1⟩,h.2⟩)
  have hb : (D ∩ T) \ S = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun _ h => h2 ⟨h.1.2,h.2⟩ h.1.1)
  have hz : Grain.fraction r ∅ = 0 := by simp [Grain.fraction]
  rw [decision_split hs ht hd hsr htr hv,ha,hb,hw,hz]
  field_simp
  ring

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.partition_difference
#print axioms QuantumLearning.Receiver.Decision.Sky.decision_split
#print axioms QuantumLearning.Receiver.Decision.Sky.decision_ceiling
#print axioms QuantumLearning.Receiver.Decision.Sky.decision_exact
