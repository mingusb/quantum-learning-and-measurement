import PhaseReadout

/-!
# One returned bit per independent laboratory

Each laboratory uses the controlled tester once and measures its own
qubit. We pull each of the two effects back through the diagonal Kraus
operators. The off-diagonal entry of the signed observable is precisely
the device overlap times the chosen phase.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate


def bitSign (x : Bool) : ℂ := if x then -1 else 1

theorem bitSign_square (x : Bool) : bitSign x * bitSign x = 1 := by
  cases x <;> simp [bitSign]

variable {E : Type} [Fintype E] {A : Bool → E → ℂ} {u : ℂ}

def localBit (A : Bool → E → ℂ) (u : ℂ) (x : Bool) : Qub :=
  ∑ e, (controlled A e)ᴴ * phaseEffect (bitSign x * u) * controlled A e

theorem localBit_entry (A : Bool → E → ℂ) (u : ℂ) (x i j : Bool) :
    localBit A u x i j = overlapEntry A i j * phaseEffect (bitSign x * u) i j := by
  rw [localBit,Matrix.sum_apply,overlapEntry,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  simp [controlled,Matrix.mul_apply,diagonal_apply]
  ring

theorem localBit_psd (A : Bool → E → ℂ) (hu : u * conj u = 1) (x : Bool) :
    (localBit A u x).PosSemidef := by
  have h : bitSign x * u * conj (bitSign x * u) = 1 := by
    cases x <;> simp [bitSign,hu]
  rw [localBit,← Matrix.nonneg_iff_posSemidef]
  exact Finset.sum_nonneg fun e _ => (Matrix.PosSemidef.conjTranspose_mul_mul_same
    (phaseEffect_psd h) (controlled A e)).nonneg

theorem localBit_total (ha : UnitArms A) (u : ℂ) :
    ∑ x, localBit A u x = 1 := by
  ext i j
  rw [Matrix.sum_apply,Fintype.sum_bool,localBit_entry,localBit_entry]
  cases i <;> cases j <;> simp [phaseEffect,fringe,bitSign,ha _] <;> ring

def signedBit (A : Bool → E → ℂ) (u : ℂ) : Qub :=
  ∑ x, bitSign x • localBit A u x

theorem signedBit_entry (A : Bool → E → ℂ) (u : ℂ) (i j : Bool) :
    signedBit A u i j = if i = j then 0 else
      if i then conj (u * overlapEntry A false true) else u * overlapEntry A false true := by
  rw [signedBit,Matrix.sum_apply,Fintype.sum_bool,Matrix.smul_apply,Matrix.smul_apply,
    localBit_entry, localBit_entry]
  cases i <;> cases j <;>
    simp [bitSign,phaseEffect,fringe,overlapEntry_adj A false true] <;> ring

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.localBit_total
#print axioms QuantumLearning.CombFactor.localBit_psd
#print axioms QuantumLearning.CombFactor.signedBit_entry

