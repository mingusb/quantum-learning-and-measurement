import ReceiverSkyFiveKernel

/-!
# Two unknown rivals exhaust all five readings under quadratic drift
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

def twoRivals (j k : Fin 12) (e : Tape Times) : Prop :=
  ∃ a b c w z : ℂ, ∀ l : Fin 5,
    e (slots l) = a+b*l.val+c*(l.val:ℂ)^2 + w*nominal j l + z*nominal k l

/-- Five complex readings leave two complex third differences. Any two of the
twelve distinct nominal rivals span both, even if all unselected pulses are
ignored. No perturbation or finite-precision argument is needed. -/
theorem any_two_rivals (j k : Fin 12) (h : j ≠ k) (e : Tape Times) :
    twoRivals j k e := by
  let f := fiveRead e
  let z := detPair f (nominal j) / detPair (nominal k) (nominal j)
  let r : ClockTrace := fun i => f i - z*nominal k i
  have hm : z*detPair (nominal k) (nominal j) = detPair f (nominal j) :=
    div_mul_cancel₀ _ (independent_pair k j h.symm)
  have hq : detPair r (nominal j) = 0 := by
    unfold detPair front back at hm ⊢
    unfold r
    linear_combination -hm
  obtain ⟨w,hu,hv⟩ := fit_one_rival r _ (nonflat_rival j) hq
  let s : ClockTrace := fun i => r i - w*nominal j i
  have ha : front s = 0 := by
    unfold front at hu
    unfold front s
    linear_combination hu
  have hb : back s = 0 := by
    unfold back at hv
    unfold back s
    linear_combination hv
  obtain ⟨a,b,c,hc⟩ := two_differences_zero s ha hb
  exact ⟨a,b,c,w,z,fun i => sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (hc i))⟩

/-- With signal e, a background of -e makes exactly the same input as the
null alternative with zero background. This covers arbitrary receivers. -/
theorem five_impostor (j k : Fin 12) (h : j ≠ k) (e : Tape Times)
    {α : Type} [Fintype α] (R : Sensor (Tape Times) α) :
    ∃ x y : Tape Times, twoRivals j k x ∧ twoRivals j k y ∧
      R.law x = R.law (y + e) := by
  exact ⟨0,-e,any_two_rivals _ _ h _,any_two_rivals _ _ h _,by rw [neg_add_cancel]⟩

theorem five_limit (j k : Fin 12) (h : j ≠ k) (e : Tape Times) :
    ¬ ∃ p, 1/2 < p ∧ ∃ (u : Times → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
        ∀ x : Tape Times, twoRivals j k x →
          p ≤ average_success (tide_reading hu M) e x := by
  rintro ⟨p,hp,u,hu,M,H⟩
  have he : e ∉ (⊤ : Submodule ℝ (Tape Times)) :=
    (identifiable _ _).mp ⟨p,hp,u,hu,M,fun x _ => H x (any_two_rivals _ _ h x)⟩
  exact he (Submodule.mem_top)

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.any_two_rivals
#print axioms QuantumLearning.Receiver.Decision.Sky.five_impostor
#print axioms QuantumLearning.Receiver.Decision.Sky.five_limit
