import CombFactorMatch
import CombFactorPhysical
import CombFactorLimit

/-!
# Agreement of the reference charges under the physical embedding

The spectator sum in the general physical model includes all flags.
Every term except the clean one has zero input and zero pulse energy.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

variable {p : Port} {E : Register}

theorem Apparatus.standby_slice (d : Apparatus P) (κ : ℝ) (t : Tester P G)
    (T : Matrix (p.input × E) G ℂ) (e : E) (f : flags P) :
    columnSlice (splitInput p P) (ketColumn (incoming T (t.standby (d.process κ))) e) f =
      if f = clean P then ketColumn (incoming T (t.run (d.rest κ) 1)) e else 0 := by
  apply PiLp.ext
  rintro ⟨a,r⟩
  change (T * t.standby (d.process κ)) (a,e) ((unpackMemory P).symm (r,f)) = _
  rw [Matrix.mul_apply]
  simp only [d.standby_entry]
  by_cases h : f = clean P
  · simp only [ite_eq_left h]
    rfl
  · simp [h]

theorem Apparatus.flag_charge (d : Apparatus P) (κ : ℝ) (t : Tester P G)
    (u : TimedTurn p P) (T : Matrix (p.input × E) G ℂ) (e : E) :
    (flagged κ u).charge (ketColumn (incoming T (t.standby (d.process κ))) e) =
      u.energy (ketColumn (incoming T (t.run (d.rest κ) 1)) e) := by
  change ∑ f : flags P, u.energy
    (columnSlice (splitInput p P) (ketColumn (incoming T (t.standby (d.process κ))) e) f) = _
  rw [Finset.sum_eq_single (clean P)]
  · rw [d.standby_slice, ite_eq_left rfl]
  · intro f _ hf
    rw [d.standby_slice, ite_eq_right hf, LiveGate.energy_zero]
  · simp

theorem Tester.spend_eq (t : Tester P G) (d : Apparatus P) (κ : ℝ) :
    t.spend (d.process κ) = t.charge κ d := by
  induction t with
  | start =>
    cases d
    rfl
  | add p E old T ht ih =>
    cases d with
    | add _ pre u =>
      rw [Apparatus.process, Tester.spend, Tester.charge, ih]
      exact congrArg (_ + ·) (sum_congr rfl (fun _ _ => pre.flag_charge κ old u T _))

theorem Apparatus.fees_eq (d : Apparatus P) (κ : ℝ) :
    (d.device κ).fees = actualCosts κ d := by
  ext a
  simp only [Device.fees, device, Set.mem_ofPred_eq, Tester.spend_eq, actualCosts]

theorem PhysicalRealization.member {J : Response P} {a : ℝ} {w : ℕ → Apparatus P}
    (h : PhysicalRealization κ J w a) (ha : inputDim P ≠ 0) :
    a ∈ physicalCosts κ J := by
  refine ⟨fun n => (w n).device κ, fun n => peak κ (w n), ?_, ?_, h.cost⟩
  · simp only [Apparatus.response_eq]
    exact h.uniform
  · intro n
    rw [Apparatus.fees_eq]
    exact isLUB_csSup (actualCosts_nonempty ha _ _) (actualCosts_bdd _ _)

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.Tester.spend_eq
#print axioms QuantumLearning.CombFactor.PhysicalRealization.member

