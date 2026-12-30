import ReceiverSkyLabelLaw

/-!
# The three messages are a deterministic function of the incoming label
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory
open scoped Classical

def mark (S : Bool → Set ℂ) (z : ℂ) : Pointer :=
  if z ∈ S true \ S false then some true
  else if z ∈ S false \ S true then some false else none

variable {S : Bool → Set ℂ} {r v w : ℝ}

lemma mark_fiber (S : Bool → Set ℂ) (i : Bool) :
    mark S ⁻¹' {some i} = S i \ S (!i) := by
  ext z
  cases i <;> by_cases a : z ∈ S true <;> by_cases b : z ∈ S false <;>
    simp [mark,a,b]

lemma blank_fiber (S : Bool → Set ℂ) :
    mark S ⁻¹' {none} = ((S true \ S false) ∪ (S false \ S true))ᶜ := by
  ext z
  by_cases a : z ∈ S true <;> by_cases b : z ∈ S false <;> simp [mark,a,b]

lemma mark_meas (hs : ∀ i, MeasurableSet (S i)) (j : Pointer) :
    MeasurableSet (mark S ⁻¹' {j}) := by
  cases j with
  | none =>
    rw [blank_fiber]
    exact (((hs true).diff (hs false)).union ((hs false).diff (hs true))).compl
  | some i =>
    rw [mark_fiber]
    exact (hs i).diff (hs (!i))

lemma overlap_blank (S : Bool → Set ℂ) (i : Bool) :
    (mark S ⁻¹' {none}) ∩ S i = S (!i) ∩ S i := by
  rw [blank_fiber]
  ext z
  cases i <;> simp only [mem_inter_iff,mem_compl_iff,mem_union,Set.mem_sdiff,
    Bool.not_true,Bool.not_false] <;> tauto

theorem mark_law (hs : ∀ i, MeasurableSet (S i) ∧ S i ⊆ impact r)
    (hv : ∀ i, Grain.fraction r (S i) = v) (hw : ∀ i, Grain.fraction r (S i \ S (!i)) = w)
    (hp : 0 < v) (i : Bool) :
    conditionalLabels r (S i) (mark S) = symbol (w/v) i := by
  funext t
  unfold conditionalLabels
  rw [hv]
  cases t with
  | none =>
    rw [overlap_blank,symbol]
    have h := hw i
    rw [fraction_inter (hs i).1 (hs (!i)).1 (hs i).2,hv] at h
    rw [div_eq_iff hp.ne',sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [h]
  | some j =>
    rw [mark_fiber,symbol]
    by_cases h : i = j
    · subst j
      rw [inter_eq_self_of_subset_left sdiff_subset,hw,ite_eq_left rfl]
    rw [ite_eq_right h]
    have ht : (!j) = i := by cases i <;> cases j <;> first | rfl | exact False.elim (h rfl)
    have h0 : (S j \ S (!j)) ∩ S i = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h' => h'.1.2 (by rw [ht]; exact h'.2)
    simp [h0,Grain.fraction]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.mark_fiber
#print axioms QuantumLearning.Receiver.Decision.Sky.blank_fiber
#print axioms QuantumLearning.Receiver.Decision.Sky.mark_meas
#print axioms QuantumLearning.Receiver.Decision.Sky.overlap_blank
#print axioms QuantumLearning.Receiver.Decision.Sky.mark_law
