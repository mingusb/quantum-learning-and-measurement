import CombFactorTaylor

/-!
# Nested polynomial trial spaces

The nth space consists of the real-frequency pullbacks of matrix
polynomials of degree strictly less than n, multiplied by (ζ−1)².
Both real and imaginary coefficients can vary.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open Metric MeasureTheory Polynomial Real
open scoped Matrix.Norms.Elementwise

variable {I : Type} [Fintype I]

abbrev Coeff (I : Type) (n : ℕ) := Fin n → Matrix I I ℂ

def polynomialTrials (κ : ℝ) (I : Type) (n : ℕ) :
    Coeff I n →ₗ[ℝ] (ℝ → Matrix I I ℂ) where
  toFun C := pullback κ (analyticPoly C)
  map_add' U V := by
    funext x
    simp only [Pi.add_apply, pullback, analyticPoly, smul_add, sum_add_distrib]
  map_smul' a U := by
    funext x
    simp only [Pi.smul_apply, pullback, analyticPoly, RingHom.id_apply, smul_comm _ a,
      ← Finset.smul_sum]

omit [Fintype I] in
theorem polynomial_admissible (hk : 0 < κ) {n : ℕ} (C : Coeff I n) :
    Admissible (polynomialTrials κ I n C) :=
  (analyticPoly_rational C).admissible hk

omit [Fintype I] in
theorem polynomial_succ (κ : ℝ) {n : ℕ} (C : Coeff I n) :
    polynomialTrials κ I (n+1) (Fin.snoc C 0) = polynomialTrials κ I n C := by
  change pullback _ (analyticPoly _) = pullback _ (analyticPoly _)
  congr 1
  funext z
  simp [analyticPoly, Fin.sum_univ_castSucc]

def polynomialScores (κ : ℝ) (F : Matrix I I ℂ) (J : ℂ → Matrix I I ℂ) (n : ℕ) : Set ℝ :=
  Set.range (fun C => score κ F J (polynomialTrials κ I n C))

theorem polynomialScores_mono (κ : ℝ) (F : Matrix I I ℂ) (J : ℂ → Matrix I I ℂ) :
    Monotone (polynomialScores κ F J) := by
  apply monotone_nat_of_le_succ
  intro n
  rintro _ ⟨C,rfl⟩
  exact ⟨Fin.snoc C 0, congrArg (score κ F J) (polynomial_succ κ C)⟩

theorem polynomialScores_subset (hk : 0 < κ) (F : Matrix I I ℂ) (J : ℂ → Matrix I I ℂ) (n : ℕ) :
    polynomialScores κ F J n ⊆ dualValues κ F J := by
  rintro _ ⟨C,rfl⟩
  exact ⟨_,polynomial_admissible hk C,rfl⟩

def polynomialCost (κ : ℝ) (F : Matrix I I ℂ) (J : ℂ → Matrix I I ℂ) (n : ℕ) : ℝ :=
  sSup (polynomialScores κ F J n)

variable [DecidableEq I] {F : Matrix I I ℂ} {J : ℂ → Matrix I I ℂ}

theorem polynomial_maximum (hk : 0 < κ) (hf : F.PosSemidef) (hj : ContinuousOn J boundary)
    (hs : ∀ z ∈ boundary, (J z).PosSemidef) (n : ℕ) :
    IsGreatest (polynomialScores κ F J n) (polynomialCost κ F J n) := by
  have h : TrialData κ F J (polynomialTrials κ I n) :=
    ⟨hk,hf,hj,hs,polynomial_admissible hk⟩
  obtain ⟨y,_,_,hm,_⟩ := h.maximum
  unfold polynomialCost polynomialScores
  rw [hm.csSup_eq]
  exact hm

theorem polynomialCost_mono (hk : 0 < κ) (hf : F.PosSemidef) (hj : ContinuousOn J boundary)
    (hs : ∀ z ∈ boundary, (J z).PosSemidef) : Monotone (polynomialCost κ F J) :=
  fun _ _ h => (polynomial_maximum hk hf hj hs _).2
    (polynomialScores_mono κ F J h (polynomial_maximum hk hf hj hs _).1)

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.polynomial_maximum
#print axioms QuantumLearning.CombFactor.polynomialCost_mono
