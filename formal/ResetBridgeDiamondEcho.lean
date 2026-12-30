import ResetBridgeDiamondMax
import EchoObstructDiamond

/-!
# Agreement with the ordinary Choi convention used for memory tests
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

namespace Diamond

open QuantumLearning.Block.Lower


open _root_.Phase.UnitaryMemory (Channel outputKernel echoAmplified echoHalfDiamond)
open QuantumLearning.Block.Last (channel)
open QuantumLearning.CombFactor (traceOut_smul)

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  {P Q : Mat (A × A)}


def normalize (X : Mat (A × A)) := (Fintype.card A : ℂ) • X

theorem channel_proc (hp : Channel P) : proc (space A A) (normalize P) := by
  refine device.mpr ⟨(hp.1.smul (show 0 ≤ (Fintype.card A : ℂ) by positivity)).nonneg,?_⟩
  change CombFactor.traceOut ((Fintype.card A : ℂ) • P) = _
  rw [traceOut_smul,hp.2]

omit [DecidableEq A] in
lemma amplification (P Z : Mat (A × A)) :
    channel (normalize P) Z = echoAmplified P Z := by
  ext i j
  simp only [channel,normalize,echoAmplified,Matrix.of_apply,Matrix.smul_apply,
    smul_eq_mul,mul_assoc,← Finset.mul_sum]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _

theorem echo_maximum (hp : Channel P) (hq : Channel Q) :
    IsGreatest {a : ℝ | ∃ X : Mat (A × A), traceNorm X ≤ 1 ∧
      traceNorm (echoAmplified Q X - echoAmplified P X) / 2 = a}
      (tAll (outputKernel A) 1 (normalize P) (normalize Q)) := by
  have hx := channel_proc hp
  have hy := channel_proc hq
  have h := stabilized (hy.1.isHermitian.sub hx.1.isHermitian)
  rw [← square,(single_identity (proper A A) hx hy).1]
  constructor
  · obtain ⟨Z,hz,he⟩ := h.1
    rw [channel_sub,amplification,amplification] at he
    exact ⟨Z,hz,by rw [he]⟩
  · rintro _ ⟨Z,hz,rfl⟩
    rw [← amplification,← amplification,← channel_sub]
    exact div_le_div_of_nonneg_right (h.2 ⟨Z,hz,rfl⟩) (by norm_num)

theorem echo (hp : Channel P) (hq : Channel Q) :
    echoHalfDiamond Q P = tAll (outputKernel A) 1 (normalize P) (normalize Q) :=
  (echo_maximum hp hq).csSup_eq

theorem echo_pure (hp : Channel P) (hq : Channel Q) :
    ∃ x : A × A → ℂ, (vecMulVec x (star x)).trace = 1 ∧
      traceNorm (echoAmplified Q (vecMulVec x (star x)) -
        echoAmplified P (vecMulVec x (star x))) / 2 = echoHalfDiamond Q P := by
  have hx := channel_proc hp
  have hy := channel_proc hq
  obtain ⟨x,ht,he⟩ := pure_attains (hy.1.isHermitian.sub hx.1.isHermitian)
  rw [channel_sub,amplification,amplification] at he
  exact ⟨x,ht,by rw [he,echo hp hq,← square,(single_identity (proper A A) hx hy).1]⟩

theorem echo_bound {R : Type*} [Fintype R] [DecidableEq R]
    (hp : Channel P) (hq : Channel Q) (Z : Mat (A × R)) :
    traceNorm (channel (normalize Q) Z - channel (normalize P) Z) / 2 ≤
      echoHalfDiamond Q P * traceNorm Z := by
  have hx := channel_proc hp
  have hy := channel_proc hq
  rw [echo hp hq,← square,(single_identity (proper A A) hx hy).1,
    ← channel_sub,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (induced _ Z) (by norm_num)

end Diamond
end QuantumLearning.Reset.Testing

#print axioms QuantumLearning.Reset.Testing.Diamond.echo
#print axioms QuantumLearning.Reset.Testing.Diamond.echo_pure
#print axioms QuantumLearning.Reset.Testing.Diamond.echo_bound
