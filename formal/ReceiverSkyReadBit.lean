import ReceiverSkyIntensity

/-!
# Data processing for a recorded crossing label and an unknown source bias
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

variable {A : Type*}

def processBit (k : Option Bool → A → ℝ) (w t : ℝ) (y : A) :=
  ∑ i, erased w t i * k i y

lemma measured_values (k : Option Bool → A → ℝ) (w t : ℝ) (y : A) :
    processBit k w t y = (1-w)*k none y +
      t*(w*k (some true) y) + (1-t)*(w*k (some false) y) := by
  rw [processBit,Fintype.sum_option,Fintype.sum_bool,(erased_atoms w t).1,
    (erased_atoms w t).2.1,(erased_atoms w t).2.2]
  ring

lemma measured_slope (k : Option Bool → A → ℝ) (w t : ℝ) (y : A) :
    deriv (fun u => processBit k w u y) t = w*k (some true) y - w*k (some false) y := by
  let a := w*k (some true) y
  let b := w*k (some false) y
  let c := (1-w)*k none y
  have h : HasDerivAt (fun u => c+u*a+(1-u)*b) (1*a+(-1)*b) t :=
    (((hasDerivAt_id' t).mul_const a).const_add c).add
      (((hasDerivAt_id' t).const_sub 1).mul_const b)
  simp only [measured_values]
  rw [h.deriv]
  unfold a b
  ring

theorem bit_data_processing [Fintype A] {k : Option Bool → A → ℝ} (hk : ∀ i, Law (k i))
    {w t : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (ht : 0 < t) (ht' : t < 1) :
    fisher (processBit k w) t ≤ w * priorF t := by
  have ht0 := sub_pos.mpr ht'
  unfold fisher
  calc
    _ ≤ ∑ y, (w*k (some true) y/t+w*k (some false) y/(1-t)) := by
      apply Finset.sum_le_sum
      intro y _
      rw [measured_slope,measured_values]
      exact mix_score (mul_nonneg hw ((hk _).1 _)) (mul_nonneg hw ((hk _).1 _))
        (mul_nonneg (sub_nonneg.mpr hu) ((hk _).1 _)) ht ht'
    _ = w * priorF t := by
      simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
        (hk _).2,mul_one,priorF]
      field_simp
      ring
end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.measured_values
#print axioms QuantumLearning.Receiver.Decision.Sky.measured_slope
#print axioms QuantumLearning.Receiver.Decision.Sky.bit_data_processing
