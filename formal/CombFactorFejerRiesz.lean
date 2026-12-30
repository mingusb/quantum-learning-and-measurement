import CombFactorSample

/-!
# Matrix Fejér–Riesz factorization in the required orientation

First make a rectangular polynomial by appending the weighted square
roots of the corrected samples. Minimum moment and compression then give
a square polynomial invertible on the entire closed disk.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology ComplexConjugate

variable {I : Type} {L : ℕ}

def rectangular (C : Fin (sampleCount L) → Matrix I I ℂ) (n : ℕ) :
    Matrix I (Fin (sampleCount L) × I) ℂ :=
  Matrix.of fun i r => conj ((sample L r.1 : ℂ)^n) * C r.1 i r.2

theorem rectangular_entry (C : Fin (sampleCount L) → Matrix I I ℂ)
    (i j : I) (z : ℂ) (t : Fin (sampleCount L)) :
    series L (rectangular C) z i (t,j) = dirichlet L z (sample L t) * C t i j := by
  simp only [series, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rectangular, of_apply,
    dirichlet, Finset.sum_mul, mul_assoc]

variable [Fintype I]

theorem rectangular_gram (C : Fin (sampleCount L) → Matrix I I ℂ) (z : ℂ) (i j : I) :
    (series L (rectangular C) z * (series L (rectangular C) z)ᴴ) i j =
      ∑ t : Fin (sampleCount L), kernel L z (sample L t) * (C t * (C t)ᴴ) i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl (fun t _ => ?_)
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [conjTranspose_apply, conjTranspose_apply, rectangular_entry, rectangular_entry,
    Complex.star_def, map_mul, kernel]
  ring

theorem matrixFejerRiesz : MatrixFejerRiesz := by
  intro J _ _ M ht hp
  obtain ⟨L, B, hb, he⟩ := sample_scaled ht hp
  choose C hc using fun t => constant_square (hb t)
  apply square_outer (L := L) (q := rectangular C) hp
  intro z hz
  ext i j
  rw [rectangular_gram]
  simp_rw [hc]
  exact he ⟨z, mem_boundary.mpr hz⟩ i j

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.matrixFejerRiesz

