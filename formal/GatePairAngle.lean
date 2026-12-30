import GatePairHybrid
import UnitaryChannel
import FisherOneBase

/-!
# The angle of a unitary pair

The minimum is over all density matrices. Compactness follows from
the tester base for the singleton deterministic set. A purification
on a second copy of the input space attains the minimum modulus.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

structure Gate (n : Type) [Fintype n] [DecidableEq n] where
  minus : Mat n
  plus : Mat n
  left : minusᴴ * minus = 1
  right : plusᴴ * plus = 1

namespace Gate

variable {n : Type} [Fintype n] [DecidableEq n]

def moduli (U : Gate n) : Set ℝ :=
  {r | ∃ ρ : Mat n, ρ.PosSemidef ∧ ρ.trace = 1 ∧ ‖(ρ * U.minusᴴ * U.plus).trace‖ = r}

theorem modulus_le (U : Gate n) {r : ℝ} (h : r ∈ U.moduli) : r ≤ 1 := by
  obtain ⟨ρ,hρ,ht,rfl⟩ := h
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hρ.nonneg
  rw [star_eq_conjTranspose] at hb
  have h := norm_inner_le_norm (𝕜 := ℂ) (pureKet B U.minus) (pureKet B U.plus)
  rwa [pureKet_inner, pureKet_unit hb.symm ht U.left, pureKet_unit hb.symm ht U.right,
    ← hb, one_mul] at h

theorem modulus_nonneg (U : Gate n) {r : ℝ} (h : r ∈ U.moduli) : 0 ≤ r := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact norm_nonneg _

variable [Nonempty n]

theorem minimum (U : Gate n) : IsLeast U.moduli (sInf U.moduli) := by
  have hv : traceless (⊥ : Submodule ℝ (Mat n)) := by
    intro T ht
    rw [Submodule.mem_bot] at ht
    rw [ht, trace_zero, Complex.zero_re]
  have hn : {F | tester (⊥ : Submodule ℝ (Mat n)) F}.Nonempty := ⟨_,uniform_tester hv⟩
  let f := fun ρ : Mat n => ‖(ρ * U.minusᴴ * U.plus).trace‖
  have hc : Continuous f := by
    have h : f = (fun ρ => ‖(U.minusᴴ * U.plus * ρ).trace‖) := by
      funext ρ
      rw [show f ρ = ‖(ρ * U.minusᴴ * U.plus).trace‖ from rfl, Matrix.mul_assoc,
        trace_mul_comm]
    rw [h]
    exact (continuous_trace_mul (U.minusᴴ * U.plus)).norm
  obtain ⟨ρ,hρ,hm⟩ := (Metrology.testers_compact ⊥).exists_isMinOn hn hc.continuousOn
  have ht : tester ⊥ ρ := hρ
  have h : IsLeast U.moduli (f ρ) := by
    refine ⟨⟨ρ,ht.1,ht.trace,rfl⟩,?_⟩
    rintro _ ⟨X,hX,he,rfl⟩
    apply isMinOn_iff.mp hm X
    refine ⟨hX,?_⟩
    intro Y hy
    have h0 := hy.2
    rw [Submodule.mem_bot, sub_eq_zero] at h0
    rw [h0, Matrix.one_mul, he]
  rw [h.csInf_eq]
  exact h

def angle (U : Gate n) : Angle :=
  ⟨Real.arccos (sInf U.moduli),Real.arccos_nonneg _,
    Real.arccos_le_pi_div_two.mpr (U.modulus_nonneg U.minimum.1)⟩

theorem angle_min (U : Gate n) : IsLeast U.moduli U.angle.k := by
  unfold Angle.k angle
  dsimp only
  rw [Real.cos_arccos (by linarith [U.modulus_nonneg U.minimum.1])
    (U.modulus_le U.minimum.1)]
  exact U.minimum

theorem lower (U : Gate n) {ρ : Mat n} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    U.angle.k ≤ ‖(ρ * U.minusᴴ * U.plus).trace‖ :=
  U.angle_min.2 ⟨ρ,hρ,ht,rfl⟩

theorem purify (U : Gate n) :
    ∃ B : Mat n, ‖pureVec B‖ = 1 ∧
      ‖⟪pureKet B U.minus,pureKet B U.plus⟫_ℂ‖ = U.angle.k := by
  obtain ⟨ρ,hρ,ht,he⟩ := U.angle_min.1
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hρ.nonneg
  rw [star_eq_conjTranspose] at hb
  refine ⟨B,pureVec_unit hb.symm ht,?_⟩
  rwa [pureKet_inner, ← hb]

/-- A contracted unnormalized one-use tester has overlap at least
its total mass times the optimal single-use modulus. -/
theorem tester_lower (U : Gate n) {F : Mat (n × n)} {b : ℝ} (hb : 0 ≤ b)
    (hF : F.PosSemidef) (hn : ∀ X, Channel X → (F*X).trace = ↑b) :
    b * U.angle.k ≤ ‖(F * vecMulVec (choiKet U.plus) (star (choiKet U.minus))).trace‖ := by
  rcases hb.eq_or_lt with h|h
  · rw [← h, zero_mul]
    exact norm_nonneg _
  have hc : (↑b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  obtain ⟨ρ,hρ,ht,he⟩ := single_slot_density (hF.smul (inv_pos.mpr h).le)
    (by
      intro X hX
      rw [Matrix.smul_mul, trace_smul, hn X hX, Complex.real_smul,
        Complex.ofReal_inv, inv_mul_cancel₀ hc])
  have h' := U.lower hρ ht
  rw [← density_pairing, ← he, ← trace_outer, Matrix.smul_mul, trace_smul,
    norm_smul, Real.norm_of_nonneg (inv_pos.mpr h).le, le_inv_mul_iff₀ h] at h'
  exact h'

end Gate

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gate.minimum
#print axioms QuantumLearning.GatePair.Gate.angle_min
#print axioms QuantumLearning.GatePair.Gate.purify
#print axioms QuantumLearning.GatePair.Gate.tester_lower
