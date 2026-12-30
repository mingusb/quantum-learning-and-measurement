import DustOrientation
import DustUniformHistory
import DustExchange
import DustDisplacement

/-! Concrete grain diameter, a completed exposure, and the calibrated population pair. -/

noncomputable section
namespace QuantumLearning.PaperWitness.Dust

set_option maxRecDepth 6000
open Receiver.Grain Receiver.Grain.Population

theorem reference_epoch :
    fraction diameter (reference diameter) = 1/4 ∧
    0 < missed diameter ∧ missed diameter < newly diameter ∧
    0 < fraction diameter (meets diameter) - 1/4 := by
  obtain ⟨h,lo,lt,_,eq,low,_⟩ := impact_result diameter_pos
  rw [← eq]
  exact ⟨h,lt_trans (by norm_num) lo,lt,lt_trans (by norm_num) low⟩

theorem shifted_epoch :
    let p := Uniform.experiment 200000 1
    0 < p.missed diameter ∧ p.missed diameter < p.newly diameter ∧
    0 < fraction diameter (p.meets diameter) - 1/4 := by
  obtain ⟨_,_,_,_,_,_,_,_,lo,lt,_,eq,low,_⟩ := Uniform.epoch_contacts 200000 1 diameter_pos
  dsimp only
  rw [← eq]
  exact ⟨lt_trans (by norm_num) lo,lt,lt_trans (by norm_num) low⟩

def baseline (f : ℂ → ℝ) := captured diameter (reference diameter) (fun _ => 0) f

theorem matched_population :
    let f := law diameter variation Complex.I
    let g := law diameter variation 1
    sameOnDisks f g ∧ baseline f = baseline g ∧
    change diameter (fun _ => 0) f < 0 ∧ 0 < change diameter (fun _ => 0) g := by
  obtain ⟨_,_,_,_,h⟩ := identical_inputs diameter_pos
  exact h

theorem calibrated_prediction :
    ∃ f ∈ permitted diameter (1-variation) 1, ContDiff ℝ ⊤ f ∧
      ((change diameter (fun _ => 0) f < 0 ∧ 1/2 ≤ baseline f) ∨
       (0 < change diameter (fun _ => 0) f ∧ baseline f ≤ 1/2)) :=
  no_sign_rule diameter_pos (record := baseline) (fun _ _ _ eq => eq) id

#print axioms reference_epoch
#print axioms shifted_epoch
#print axioms matched_population
#print axioms calibrated_prediction

end QuantumLearning.PaperWitness.Dust
