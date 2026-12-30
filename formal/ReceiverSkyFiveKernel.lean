import ReceiverSkyFiveDistance

/-!
# The invisible signals are exactly a quadratic background and one rival
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

theorem two_differences_zero (f : ClockTrace) (hf : front f = 0) (hg : back f = 0) :
    ∃ a b c : ℂ, ∀ i : Fin 5, f i = a+b*i.val + c*(i.val:ℂ)^2 := by
  refine ⟨f 0,(4*f 1-3*f 0-f 2)/2,(f 2-2*f 1+f 0)/2,?_⟩
  unfold front at hf
  unfold back at hg
  intro i
  fin_cases i <;> norm_num
  all_goals first | ring1 | linear_combination hf | linear_combination 3*hf+hg

theorem nonflat_rival (j : Fin 12) : front (nominal j) ≠ 0 ∨ back (nominal j) ≠ 0 := by
  have h : ∃ i : Fin 12, i ≠ j := exists_ne j
  obtain ⟨i,hi⟩ := h
  by_contra! hn
  exact independent_pair i j hi (by rw [detPair,hn.1,hn.2];ring)

theorem fit_one_rival (f g : ClockTrace)
    (hg : front g ≠ 0 ∨ back g ≠ 0) (h : detPair f g = 0) :
    ∃ z : ℂ, front f = z*front g ∧ back f = z*back g := by
  unfold detPair at h
  rcases hg with hg|hg
  · refine ⟨front f / front g,(div_mul_cancel₀ _ hg).symm,?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff hg]
    linear_combination -h
  · refine ⟨back f / back g,?_,(div_mul_cancel₀ _ hg).symm⟩
    rw [div_mul_eq_mul_div,eq_div_iff hg]
    linear_combination h

/-- Exactly the allowed backgrounds are invisible to the measurement. -/
theorem full_kernel (j : Fin 12) (v : Tape Times) :
    v ∈ rejectedBy (nominal j) ↔ interferes j v := by
  refine ⟨?_,fun h => rejected h⟩
  intro h
  obtain ⟨z,hf,hg⟩ := fit_one_rival (fiveRead v) _ (nonflat_rival j) h
  let r : ClockTrace := fun k => fiveRead v k - z*nominal j k
  have ha : front r = 0 := by
    unfold front at hf
    unfold front r
    linear_combination hf
  have hb : back r = 0 := by
    unfold back at hg
    unfold back r
    linear_combination hg
  obtain ⟨a,b,c,hq⟩ := two_differences_zero r ha hb
  refine ⟨a,b,c,z,fun i => ?_⟩
  exact sub_eq_iff_eq_add.mp (hq i)

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.two_differences_zero
#print axioms QuantumLearning.Receiver.Decision.Sky.nonflat_rival
#print axioms QuantumLearning.Receiver.Decision.Sky.fit_one_rival
#print axioms QuantumLearning.Receiver.Decision.Sky.full_kernel
