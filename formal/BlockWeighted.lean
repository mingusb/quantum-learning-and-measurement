import BlockRelabel

/-!
# Assembling weighted laboratory branches

The square roots of the quadrature weights multiply the Kraus operators.
The new record includes the sampled branch index.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  {M : Type u} [Fintype M] [DecidableEq M]
  {r k n : ℕ} {Ω : Type v} {p : Mat (B × P) → Ω → ℝ}
  {c : Ω → ℕ} {E : Finset Ω} {ρ : Mat (B × P) → Mat M}

private theorem fiber {Ω : Fin n → Type v} [∀ i, Fintype (Ω i)] (i : Fin n) :
    (univ.filter fun z : Σ i, Ω i => z.1 = i) =
      univ.map (Function.Embedding.sigmaMk (β := Ω) i) := by
  ext ⟨j, y⟩
  simp only [mem_filter, mem_univ, true_and, mem_map]
  constructor
  · rintro rfl
    exact ⟨y, rfl⟩
  · rintro ⟨z, hz⟩
    exact (congrArg Sigma.fst hz).symm

theorem Laboratory.weighted {Ω : Fin n → Type v} [∀ i, Fintype (Ω i)]
    {N G : Type u} [Fintype N] [DecidableEq N] [Fintype G]
    {q : ∀ i, Mat (B × P) → Ω i → ℝ} {a : ∀ i, Ω i → ℕ}
    (K : Fin n → G → Matrix N M ℂ) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i • (∑ g, (K i g)ᴴ * K i g) = 1)
    (h : ∀ i, Laboratory r (q i) (a i) k univ (fun X => instrument (K i) (ρ X))) :
    Laboratory r (Ω := Σ i, Ω i) (fun X z => w z.1 * q z.1 X z.2)
      (fun z => a z.1 z.2) k univ ρ := by
  let J := fun i g => Real.sqrt (w i) • K i g
  refine .branch Sigma.fst J ?_ ?_
  · simpa only [J, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Real.mul_self_sqrt (hw _), Finset.smul_sum] using ht
  · intro i
    have he (X : Mat (B × P)) :
        instrument (J i) (ρ X) = w i • instrument (K i) (ρ X) := by
      simp only [instrument, J, conjTranspose_smul, star_trivial, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (hw i), Finset.smul_sum]
    simp_rw [he, fiber]
    exact (h i).embed _ (w i) (fun _ _ => rfl) (fun _ => rfl)

end Last

#print axioms Last.Laboratory.weighted

end QuantumLearning.Block

