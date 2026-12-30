import StopBridgeCapacityWitness
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {m : ℕ} {f : Θ → Mat D} {X : Θ → Mat A} {P : Ω → Θ → ℝ}
  {C : ι → Operation (Entry D A) B}
theorem preparation {ρ : Mat A} (hρ : ρ.PosSemidef) :
    ∃ T : Operation Unit A, T.push 1 = ρ := by
  obtain ⟨F,hf⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [Matrix.star_eq_conjTranspose] at hf
  let K (a : A) : Matrix A Unit ℂ := Matrix.of fun i _ => Fᴴ i a
  refine ⟨⟨A,inferInstance,K⟩,?_⟩
  change ∑ a, K a * 1 * (K a)ᴴ = ρ
  rw [hf]
  ext i j
  simp [Matrix.sum_apply,Matrix.mul_apply,K]

omit [Fintype Ω] in
theorem specialize {ρ : Mat A} (hρ : ρ.PosSemidef)
    (H : Ω → Mat (R × A)) (hh : ∀ y, (H y).PosSemidef) :
    ∃ J : Ω → Mat R, (∀ y, (J y).PosSemidef) ∧
      ∀ y (Z : Mat R), (J y * Z).trace = (H y * (Z ⊗ₖ ρ)).trace := by
  obtain ⟨T,ht⟩ := preparation hρ
  let a : R × Unit ≃ R := ⟨Prod.fst,fun i => (i,()),fun _ => rfl,fun _ => rfl⟩
  let U := accompany R T
  refine ⟨fun y => (U.pull (H y)).submatrix a.symm a.symm,
    fun y => (U.pull_psd (hh y)).submatrix _,?_⟩
  intro y Z
  have he : Z.submatrix a a = Z ⊗ₖ (1 : Mat Unit) := by
    ext i j
    simp [Matrix.kroneckerMap_apply,a]
  rw [submatrix_pair,he,Operation.pairing]
  unfold U
  rw [accompany_apply,ht]

#print axioms preparation
#print axioms specialize
end Phase.MemorySchedule.Capacity
