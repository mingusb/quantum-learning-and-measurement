import ReceiverEffort
import ReceiverSeparation

/-!
# From a finite integer witness to one protected measurement
-/

noncomputable section
namespace QuantumLearning.Receiver

open _root_.Phase _root_.Phase.Metrology GuardedPhase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

def measured (z : Step → Orientation) (d : Direction) (i : Step) :=
  (z i).rate (exposures i) d

def Achieves (a : ℝ) : Prop :=
  0 < a ∧ ∃ (z : Step → Orientation) (Z : Step → Mat Wire),
    (∀ i, cross channelSpace (Z i)) ∧
    Calibrated (fun d y => finalLaw exposureLoss (measured z d) Z (signPOVM y)) a (1/a^2)

def centered (es : List Entry) (n : ℕ) : Bool :=
  decide ((es.map Entry.x).sum = 0) && decide ((es.map Entry.y).sum = 0) &&
    decide ((es.map Entry.dot).sum = (n:ℤ))

theorem centered_rate {es : List Entry} {n : ℕ} (hc : centered es n = true) (d : Direction) :
    whole es d = (n:ℝ) * d.signal := by
  simp only [centered,Bool.and_eq_true,decide_eq_true_eq] at hc
  simp only [whole,hc.2,hc.1.1,hc.1.2,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero]

theorem inputs_agree {A : Step → Entry}
    (ha : (List.ofFn A).map Entry.input = template) (z : Step → Orientation) (d : Direction) :
    reads z A d = measured z d := by
  rw [List.map_ofFn,← exposures_eq] at ha
  have he : Entry.input ∘ A = exposures := List.ofFn_injective ha
  funext i
  exact congrArg (fun p => (z i).rate p d) (congrFun he i)

set_option maxRecDepth 8000
set_option maxHeartbeats 900000

theorem realize_corrected {es : List Entry} {H n : ℕ}
    (he : es.map Entry.input = template) (hh : 0 < H) (hn : 0 < n)
    (hc : centered es n = true) (hv : es.all (fun e => decide (e.suitable H)) = true) :
    ∃ a : ℝ, Achieves a ∧
      a^2 = (n:ℝ)^2 * (scaledCost H : ℝ)^200 / ((H:ℝ)^2 * totalCost H es) := by
  have hl : es.length = 200 := by rw [← List.length_map (f := Entry.input),he,template_size]
  obtain ⟨A,rfl⟩ := as_family hl
  have h (i : Step) : (A i).suitable H :=
    of_decide_eq_true (List.all_eq_true.mp hv (A i) (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hb : levels H A ∈ cube Step := fun i => Entry.level_valid (h i) hh
  obtain ⟨z,hz⟩ := reads_eq h
  obtain ⟨Z,hZ,hlaw⟩ := one_device exposureLoss_valid hb
  let a := (n:ℝ) / H / normalizer (lossRatios exposureLoss) (levels H A)
  have ha : 0 < a := div_pos (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hh))
    (normalizer_pos ratios_pos _)
  refine ⟨a,⟨ha,z,Z,hZ,sign_calibration
    (fun d t => sign_prob exposureLoss_valid hZ (measured z d) t) ha ?_⟩,?_⟩
  · intro d y
    have hy := hlaw (reads z A d) y
    have hw : GuardedPhase.response (reads z A d) (lossRatios exposureLoss) (levels H A) = a*d.signal := by
      rw [GuardedPhase.response,hz,centered_rate hc]
      dsimp [a]
      ring
    rw [hw,inputs_agree he] at hy
    exact hy
  · dsimp [a]
    rw [div_pow,div_pow,product_cost A hh]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
    ring

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.centered_rate
#print axioms QuantumLearning.Receiver.inputs_agree
#print axioms QuantumLearning.Receiver.realize_corrected

