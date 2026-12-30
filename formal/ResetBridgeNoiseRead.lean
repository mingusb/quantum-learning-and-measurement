import ResetBridgeNoiseSlope
import ResetBridgeReceiver

/-!
# Optimal information for any purification and realization of testers
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Pure
variable {R : Type} [Fintype R] (x : Q × R → ℂ)


open StopBridge

variable [DecidableEq R]

theorem log_slope (v : ℝ) (ht : (vecMulVec x (star x)).trace = 1) :
    LogSlope (curve x v) (slope x v) :=
  ⟨slope_hermitian x v,((derivative x v).deriv.trans (slope_product x v ht).symm)⟩

theorem information (hv : Visible v) (ht : (vecMulVec x (star x)).trace = 1) :
    qfi (curve x v) = 4*v^2*population x 0*population x 1 := by
  rw [(log_slope x v ht).qfi_eq (regular x hv),(derivative x v).deriv,slope_energy]

theorem single_bound (hv : Visible v) (ht : (vecMulVec x (star x)).trace = 1) :
    qfi (curve x v) ≤ v^2 := by
  have he := populations x
  rw [ht,Complex.one_re] at he
  have h : 4*population x 0*population x 1 ≤ 1 := by
    nlinarith only [sq_nonneg (population x 0-population x 1),congrArg (·^2) he]
  rw [information x hv ht]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg v)]

theorem attainable (hv : Visible v) (ht : (vecMulVec x (star x)).trace = 1) :
    IsGreatest {a : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (E : Ω → Mat (Q × R)),
      POVM E ∧ StopFilter.information (read E (curve x v)) = a}
      (4*v^2*population x 0*population x 1) := by
  rw [← information x hv ht]
  constructor
  · obtain ⟨H,hh,he⟩ := (regular x hv).measured
    exact ⟨Q × R,inferInstance,H,hh,he⟩
  · rintro _ ⟨_,_,_,hh,rfl⟩
    exact hh.le_qfi (regular x hv)

end Pure

open _root_.Phase.UnitaryMemory (choiKet choiOp)
open QuantumLearning.Reset.Testing.Diamond (pull purification pure_output)

theorem realize {A B Ω : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty B] [Fintype Ω] {H : Ω → Mat (B × A)}
    (hh : ∀ y, (H y).PosSemidef)
    (ht : tester (Reset.Testing.Diamond.space B A) (∑ y, H y)) :
    ∃ (x : A × A → ℂ) (E : Ω → Mat (B × A)),
      (vecMulVec x (star x)).trace = 1 ∧ StopBridge.POVM E ∧
      ∀ y X, rp (H y) X = rp (E y) (Block.Last.channel X (vecMulVec x (star x))) := by
  have : Nonempty Ω := by
    by_contra! h
    have he := ht.trace
    simp at he
  obtain ⟨L,hl,hg⟩ := purification ht
  obtain ⟨E,he,hu,he'⟩ := Reset.receiver hh hg
  refine ⟨choiKet Lᵀ,E,hl,⟨he,hu⟩,?_⟩
  intro y X
  change _ = rp (E y) (Block.Last.channel X (choiOp Lᵀ))
  rw [pure_output,← he' y]
  exact Reset.Testing.pullback _ _ _

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.Pure.information
#print axioms QuantumLearning.GuardedPhase.Visibility.Pure.attainable
#print axioms QuantumLearning.GuardedPhase.Visibility.realize
