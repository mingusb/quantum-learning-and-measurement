import EchoObstructCircuit
import EchoObstructChannel

/-!
# Exact-budget implementation and the fixed-order lower bound

The remaining m % 4 calls act on a separate qubit initialized to the plus
state.  Its final trace is one, so discarding it leaves the same target
on every input matrix, including off-diagonal matrix units.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.UnitaryMemory

def echoPadded (m : ℕ) (V X : Mat (Fin 2)) : Mat (Fin 2) :=
  let U := (V ^ (m%4)) ⊗ₖ echoFour m V
  QuantumLearning.CombFactor.traceOut (U * (echoPlus ⊗ₖ X) * Uᴴ)

theorem echoPadded_eq (m : ℕ) {V : Mat (Fin 2)} (hv : Vᴴ * V = 1) (X : Mat (Fin 2)) :
    echoPadded m V X = echoFour m V * X * (echoFour m V)ᴴ := by
  have hpow : (V ^ (m%4))ᴴ * V ^ (m%4) = 1 :=
    mem_unitaryGroup_iff'.mp (pow_mem (mem_unitaryGroup_iff'.mpr hv) (m%4))
  have ht := echoPlusOut_trace hpow
  dsimp only [echoPadded]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  ext i j : 1
  simp only [QuantumLearning.CombFactor.traceOut, Matrix.of_apply, Matrix.kroneckerMap_apply,
    ← Finset.sum_mul]
  change (echoPlusOut (V ^ (m%4))).trace * _ = _
  rw [ht, one_mul]

theorem echoPadded_choi (m : ℕ) {V : Mat (Fin 2)} (hv : Vᴴ * V = 1) (p q : Fin 2) :
    echoPadded m V (Matrix.single p q 1) = echoSlice (echoChoi (echoFour m V)) p q := by
  rw [echoPadded_eq m hv]
  ext i j : 1
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, echoSlice, echoChoi, choiOp, choiKet,
    vecMulVec]

theorem echoPadded_state (m : ℕ) {V : Mat (Fin 2)} (hv : Vᴴ * V = 1) :
    echoPadded m V echoPlus = echoPlusOut (echoFour m V) :=
  echoPadded_eq m hv _

theorem echoFixedOrderChannelLower {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n)
    {δ : ℝ} (hd : 0 ≤ δ) (F : Mat (Fin 2 × Fin 2) →ₗ[ℂ] Mat (Fin 2 × Fin 2))
    (hf : ∀ C, Channel C → Channel (F C)) :
    ∃ V : Mat (Fin 2), Vᴴ * V = 1 ∧ ‖V - 1‖ ≤ δ ∧
      min 1 ((n : ℝ)*((m : ℝ)*δ)^2) / 57624 ≤
        echoHalfDiamond (echoChannelCopies n (F (echoChoi (pureGate m 1 V))))
          (echoChannelCopies n (echoChoi (echoFour m V))) := by
  obtain ⟨s,hball,he⟩ := echoChannelLower hm hn hd F hf
  exact ⟨echoZ s, echoZ_unitary s, hball, by rw [echo_pureGate_id hm, echoFour_comm]; exact he⟩

#print axioms echoPadded_eq
#print axioms echoPadded_choi
#print axioms echoPadded_state
#print axioms echoFixedOrderChannelLower
end Phase.UnitaryMemory
