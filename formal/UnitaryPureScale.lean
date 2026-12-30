import UnitaryGram

/-!
# Scaling of the entire covariance region

A congruence on the estimate indices rescales the full complex Gram
block. No inverse of a covariance matrix or of a sensor Gram matrix is
needed, even for the reverse direction.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section
namespace Phase.UnitaryMemory

variable {n : Type} [Fintype n] {m p r : ℕ}
  {A : Option (Fin p) → Mat n} {ρ : Mat n}
  {G : Matrix (Fin r) (Fin p) ℝ} {V : Matrix (Fin r) (Fin r) ℝ}
  {L : Matrix (Fin r) (Option (Fin p)) ℂ}

theorem Feasible.rescale {j : ℕ} (hf : Feasible m A G V ρ L)
    (s : ℝ) (he : (j : ℝ) * s = (m : ℝ)) :
    Feasible j A G (s ^ 2 • V) ρ (s • L) := by
  refine ⟨hf.rho_psd,hf.rho_trace,?_,?_,?_⟩
  · have h := hf.gram.mul_mul_conjTranspose_same
      (fromBlocks (s • (1 : Mat (Fin r))) 0 0 (1 : Mat (Option (Fin p))))
    rw [Matrix.map_smul _ _ (fun a => by simp [Complex.real_smul])]
    simpa [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, sq] using h
  · intro a
    rw [Matrix.smul_apply, hf.zero, smul_zero]
  · intro a i
    rw [Matrix.smul_apply, Complex.real_smul, Complex.re_ofReal_mul, ← hf.gain, ← he]
    ring

theorem feasible_one_iff (hm : 0 < m) :
    (∃ ρ L, Feasible m A G V ρ L) ↔
    ∃ ρ L, Feasible 1 A G ((m : ℝ) ^ 2 • V) ρ L := by
  constructor
  · rintro ⟨ρ,L,h⟩
    exact ⟨ρ,(m : ℝ) • L,h.rescale _ (by simp)⟩
  · rintro ⟨ρ,L,h⟩
    have hm' : (m : ℝ) ≠ 0 := by positivity
    refine ⟨ρ,(m : ℝ)⁻¹ • L,?_⟩
    simpa only [smul_smul, ← mul_pow, inv_mul_cancel₀ hm', one_pow, one_smul] using
      h.rescale (j := m) (m : ℝ)⁻¹ (by simp [hm'])

#print axioms Feasible.rescale
#print axioms feasible_one_iff

end Phase.UnitaryMemory
