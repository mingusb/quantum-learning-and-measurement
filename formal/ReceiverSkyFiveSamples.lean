import ReceiverSkyTimeBounds
import ReceiverDecisionDriftInteger

/-!
# Five of the actual pulse times can reject a quadratic and a competing template
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

/-- These slots all carry the same action per unit of tidal field. -/
def slots : Fin 5 → Times :=
  ![((99,2),false),((50,0),false),((0,0),true),((50,0),true),((99,2),true)]

theorem equal_samples (i : Fin 5) :
    mult (slots i).1 = 1 ∧ sampleTime (slots i) = 25000 * i.val := by
  fin_cases i <;> norm_num [slots,mult,delay,sampleTime]

abbrev ClockTrace := Fin 5 → ℂ

def front (f : ClockTrace) := f 3 - 3*f 2 + 3*f 1 - f 0
def back (f : ClockTrace) := f 4 - 3*f 3 + 3*f 2 - f 1
def detPair (f g : ClockTrace) := front f * back g - back f * front g
def fiveRead (v : Tape Times) : ClockTrace := fun i => v (slots i)

def rejectedBy (g : ClockTrace) : Submodule ℝ (Tape Times) where
  carrier := {v | detPair (fiveRead v) g = 0}
  zero_mem' := by simp [detPair,front,back,fiveRead]
  add_mem' := by
    intro x y hx hy
    change detPair (fiveRead x) g = 0 at hx
    change detPair (fiveRead y) g = 0 at hy
    change detPair (fiveRead (x+y)) g = 0
    unfold detPair front back fiveRead at *
    simp only [PiLp.add_apply]
    linear_combination hx + hy
  smul_mem' := by
    intro c v hv
    change detPair (fiveRead v) g = 0 at hv
    change detPair (fiveRead (c • v)) g = 0
    unfold detPair front back fiveRead at *
    simp only [PiLp.smul_apply,Complex.real_smul]
    linear_combination (c:ℂ) * hv

theorem removes (g : ClockTrace) (a b c z : ℂ) (v : Tape Times)
    (hv : ∀ i : Fin 5, v (slots i) = a+b*i.val+c*(i.val:ℂ)^2+z*g i) :
    v ∈ rejectedBy g := by
  change detPair (fiveRead v) g = 0
  unfold detPair front back fiveRead
  simp only [hv]
  norm_num
  ring

theorem signal_five (f g : ClockTrace) (hf : detPair f g ≠ 0) {q : ℂ} (hq : q ≠ 0)
    (e : Tape Times) (he : ∀ i, e (slots i) = q*f i) :
    e ∉ rejectedBy g := by
  change ¬detPair (fiveRead e) g = 0
  have h : detPair (fiveRead e) g = q * detPair f g := by
    unfold detPair front back fiveRead
    simp only [he]
    ring
  rw [h]
  exact mul_ne_zero hq hf

theorem real_series (F : Times → ℂ) (i : Fin 5) :
    historyAction F (slots i) = ((unitAction * 10^70 : ℝ) : ℂ) * F (slots i) := by
  rw [sample_scaled,pulseScale,(equal_samples i).1,Nat.cast_one,mul_one,Complex.real_smul]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.equal_samples
#print axioms QuantumLearning.Receiver.Decision.Sky.removes
#print axioms QuantumLearning.Receiver.Decision.Sky.signal_five
#print axioms QuantumLearning.Receiver.Decision.Sky.real_series
