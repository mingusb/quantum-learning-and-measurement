import ReceiverSkyLabelLaw
import ReceiverSkyDirection

/-!
# Resampling from the common and exclusive regions reproduces every finite label observation
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

variable {A : Type*} [Fintype A] {S T : Set ℂ} {r v w : ℝ}

lemma area_weights (hw : 0 < w) (hu : w < v) (x y : ℝ) :
    (1-w/v)*(y/(v-w)) + (w/v)*((x-y)/w) = x/v := by
  have hp := hw.trans hu
  have hd := sub_pos.mpr hu
  field_simp
  ring

lemma common_mass (hs : MeasurableSet S) (ht : MeasurableSet T) (hi : S ⊆ impact r)
    (hv : Grain.fraction r S = v) (hw : Grain.fraction r (S \ T) = w) :
    Grain.fraction r (S ∩ T) = v-w := by
  rw [fraction_inter hs ht hi, Set.inter_comm,hv] at hw
  linarith only [hw]

omit [Fintype A] in
lemma rebuild_label (hs : MeasurableSet S) (ht : MeasurableSet T) (hi : S ⊆ impact r)
    (hv : Grain.fraction r S = v) (hw : Grain.fraction r (S \ T) = w)
    (hp : 0 < w) (hu : w < v) {f : ℂ → A}
    (hf : ∀ i, MeasurableSet (f ⁻¹' {i})) (a : A) :
    (1-w/v)*conditionalLabels r (S ∩ T) f a + (w/v)*conditionalLabels r (S \ T) f a =
      conditionalLabels r S f a := by
  unfold conditionalLabels
  rw [common_mass hs ht hi hv hw,hw,hv,split_labels hs ht hi (hf a)]
  exact area_weights hp hu _ _

def recoverLabels (r : ℝ) (S : Bool → Set ℂ) (f : ℂ → A) : Pointer → A → ℝ
  | none => conditionalLabels r (S true ∩ S false) f
  | some i => conditionalLabels r (S i \ S (!i)) f

lemma recovery_law {S : Bool → Set ℂ}
    (hs : ∀ i, MeasurableSet (S i) ∧ S i ⊆ impact r)
    (hv : ∀ i, Grain.fraction r (S i) = v) (hw : ∀ i, Grain.fraction r (S i \ S (!i)) = w)
    (hp : 0 < w) (hu : w < v) {f : ℂ → A}
    (hf : ∀ i, MeasurableSet (f ⁻¹' {i})) (t : Pointer) :
    Law (recoverLabels r S f t) := by
  cases t with
  | none =>
    apply conditional_law ((hs true).1.inter (hs false).1)
      (inter_subset_left.trans (hs true).2) _ hf
    rw [common_mass (hs true).1 (hs false).1 (hs true).2 (hv true) (hw true)]
    exact sub_pos.mpr hu
  | some i =>
    apply conditional_law ((hs i).1.diff (hs (!i)).1)
      (sdiff_subset.trans (hs i).2) _ hf
    rwa [hw]

omit [Fintype A] in
lemma label_recovery {S : Bool → Set ℂ}
    (hs : ∀ i, MeasurableSet (S i) ∧ S i ⊆ impact r)
    (hv : ∀ i, Grain.fraction r (S i) = v) (hw : ∀ i, Grain.fraction r (S i \ S (!i)) = w)
    (hp : 0 < w) (hu : w < v) {f : ℂ → A}
    (hf : ∀ i, MeasurableSet (f ⁻¹' {i})) (i : Bool) (a : A) :
    ∑ t, symbol (w/v) i t * recoverLabels r S f t a = conditionalLabels r (S i) f a := by
  have h := rebuild_label (hs i).1 (hs (!i)).1 (hs i).2 (hv i) (hw i) hp hu hf a
  rw [Fintype.sum_option,Fintype.sum_bool]
  cases i
  · rw [Set.inter_comm (S false) (S (!false))] at h
    simpa [symbol,recoverLabels] using h
  simpa [symbol,recoverLabels] using h

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.area_weights
#print axioms QuantumLearning.Receiver.Decision.Sky.common_mass
#print axioms QuantumLearning.Receiver.Decision.Sky.rebuild_label
#print axioms QuantumLearning.Receiver.Decision.Sky.recovery_law
#print axioms QuantumLearning.Receiver.Decision.Sky.label_recovery
