import WordSelectionFisherNetwork

/-!
# A linear matrix representation of a uniform amplitude bound
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open WordContour WordArms
variable {n : Type} [Fintype n] [DecidableEq n]
    {S : Submodule ℝ (Mat n)} {V W X D Z : Mat n}
    {r b K : ℝ}

def MatrixBound (S : Submodule ℝ (Mat n)) (b : ℝ) (Z : Mat n) :=
  ∃ P : Mat n, P - b • 1 ∈ S ∧ (fromBlocks P Z Zᴴ 1).PosSemidef

theorem block_iff (hv : traceless S) (hb : 0 ≤ b) :
    MatrixBound S b Z ↔ ∀ F, tester S F → ampSq F Z ≤ b := by
  let _ : Invertible (1 : Mat n) := ⟨1,Matrix.one_mul _,Matrix.one_mul _⟩
  have schur (P : Mat n) :
      (fromBlocks P Z Zᴴ 1).PosSemidef ↔ (P-Z*Zᴴ).PosSemidef := by
    simpa only [inv_one,Matrix.mul_one] using Matrix.PosDef.fromBlocks₂₂ P Z
      (Matrix.PosDef.one (n:=n) (R:=ℂ))
  constructor
  · rintro ⟨P,hP,hz⟩ F hf
    have h := (schur P).mp hz
    have hp : P.PosSemidef := by simpa using h.add (posSemidef_self_mul_conjTranspose Z)
    have he := (tester_affine.mp hf).2.2 _ hP (hp.isHermitian.sub
      (PosSemidef.one.smul hb).isHermitian)
    rw [rp_comm, rp_sub, rp_smul, rp_one, hf.trace, Complex.one_re, mul_one] at he
    have hn := rp_nonneg hf.1 h
    rw [rp_sub] at hn
    unfold ampSq
    linarith
  · intro h
    obtain ⟨Y,hY,hy⟩ := dominate hv (posSemidef_self_mul_conjTranspose Z) hb h
    exact ⟨b • Y, by rw [← smul_sub]; exact S.smul_mem b hY.2,(schur _).mpr hy⟩

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.block_iff

