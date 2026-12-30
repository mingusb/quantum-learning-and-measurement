import ReceiverSkyStellarTest

/-!
# Norm of the finite difference measurement on the pulse tape
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

def coefficient (g : ClockTrace) : ClockTrace :=
  ![-back g,3*back g+front g,-3*back g-3*front g,back g+3*front g,-front g]

theorem expanded_det (f g : ClockTrace) :
    detPair f g = ∑ i, coefficient g i * f i := by
  simp [Fin.sum_univ_succ,coefficient,detPair,front,back]
  ring

theorem slots_injective : Function.Injective slots := by
  intro i j h
  have hi := (equal_samples i).2
  have hj := (equal_samples j).2
  rw [h,hj] at hi
  have hv : (j.val:ℝ) = (i.val:ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast hv.symm)

def responseFive (g : ClockTrace) (e : Tape Times) := detPair (fiveRead e) g

theorem restrict_five (e : Tape Times) :
    ∑ i, ‖e (slots i)‖ ≤ ‖e‖ := by
  rw [PiLp.norm_eq_of_L1]
  have he : ∑ i ∈ Finset.univ.image slots, ‖e i‖ = ∑ i, ‖e (slots i)‖ :=
    Finset.sum_image slots_injective.injOn
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)

theorem response_sub (g : ClockTrace) (e v : Tape Times) :
    responseFive g (e - v) = responseFive g e - responseFive g v := by
  simp only [responseFive,expanded_det,fiveRead,PiLp.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem response_single (g : ClockTrace) (i : Fin 5) (b : ℂ) :
    responseFive g (slot (slots i) b) = coefficient g i * b := by
  simp only [responseFive,expanded_det,fiveRead]
  change ∑ j, coefficient g j * (PiLp.single 1 (slots i) b : Tape Times) (slots j) = _
  simp [PiLp.single_apply,slots_injective.eq_iff]

theorem response_norm (g : ClockTrace) (i : Fin 5)
    (hh : ∀ j, ‖coefficient g j‖ ≤ ‖coefficient g i‖) (e : Tape Times) :
    ‖responseFive g e‖ ≤ ‖coefficient g i‖ * ‖e‖ := by
  rw [responseFive,expanded_det]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (restrict_five e) (norm_nonneg (coefficient g i)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hh j) (norm_nonneg _)

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.expanded_det
#print axioms QuantumLearning.Receiver.Decision.Sky.slots_injective
#print axioms QuantumLearning.Receiver.Decision.Sky.restrict_five
#print axioms QuantumLearning.Receiver.Decision.Sky.response_sub
#print axioms QuantumLearning.Receiver.Decision.Sky.response_single
#print axioms QuantumLearning.Receiver.Decision.Sky.response_norm
