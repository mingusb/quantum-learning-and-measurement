import ResetBridgeTransform
import UnitaryWhiten

/-!
# Reducing a singular joint report to exactly its response rank
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology
open QuantumLearning.StopBridge

noncomputable section
namespace QuantumLearning.Reset.Precision

variable {p h r : ℕ} {Ω : Type} [Fintype Ω]
variable {P : Ω → (Fin p → ℝ) → ℝ} {Y : Fin h → Ω → ℝ}
variable {μ : Fin h → ℝ}
variable {G : Matrix (Fin h) (Fin p) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
variable {b : ℝ} {B : Procedures (Fin p → ℝ)}


theorem Centered.within (hj : Centered P Y G V) (hp : Law P) :
    ∃ H : Matrix (Fin h) (Fin p) ℝ, V * H = G := by
  obtain ⟨D,hd⟩ := Phase.UnitaryMemory.matrix_section V
  have hm : Gᵀ * D * V = Gᵀ := by
    apply Matrix.mulVec_injective
    funext x
    have hz : V *ᵥ ((D * V) *ᵥ x - x) = 0 := by
      rw [mulVec_sub,mulVec_mulVec,← Matrix.mul_assoc,hd,sub_self]
    have he := hj.kernel hp hz
    rwa [mulVec_sub,mulVec_mulVec,← Matrix.mul_assoc,sub_eq_zero] at he
  have hs : Vᵀ = V := by simpa using (hj.positive hp).isHermitian.eq
  refine ⟨Dᵀ * G,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,hs] using
    congrArg Matrix.transpose hm

theorem Centered.whiten (hj : Centered P Y G V) (hp : Law P) (hr : G.rank = r) :
    ∃ (Z : Fin r → Ω → ℝ) (D : Matrix (Fin r) (Fin p) ℝ) (R : Matrix (Fin h) (Fin r) ℝ),
      Centered P Z D 1 ∧ R * D = G ∧ R * Rᵀ ≤ V := by
  obtain ⟨H,hh⟩ := hj.within hp
  have hv := (hj.positive hp).nonneg
  have ht : (CFC.sqrt V)ᵀ = CFC.sqrt V := by
    simpa using (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian.eq
  have he : (CFC.sqrt V)ᵀ * CFC.sqrt V = V := by rw [ht,CFC.sqrt_mul_sqrt_self _ hv]
  obtain ⟨T,R,hi,hg,ho⟩ := Phase.UnitaryMemory.reduction he hh hr
  have hz := hj.transform T
  rw [hi] at hz
  exact ⟨_,_,R,hz,hg,Matrix.le_iff.mpr ho⟩

theorem Joint.whiten (hj : Joint P Y μ G V) (hp : Law P) (hr : G.rank = r) :
    ∃ (Z : Fin r → Ω → ℝ) (D : Matrix (Fin r) (Fin p) ℝ) (R : Matrix (Fin h) (Fin r) ℝ),
      Centered P Z D 1 ∧ R * D = G ∧ R * Rᵀ ≤ V :=
  (hj.centered hp).whiten hp hr

end QuantumLearning.Reset.Precision

#print axioms QuantumLearning.Reset.Precision.Centered.within
#print axioms QuantumLearning.Reset.Precision.Joint.whiten
