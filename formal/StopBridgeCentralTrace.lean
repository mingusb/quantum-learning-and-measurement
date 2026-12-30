import StopBridgeTraceless

open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
namespace Queries

variable {H : Fin p → Mat n} {Θ Ψ : Operation n n} {X R : Mat n}

def correction (R : Mat n) : Operation n n where
  toFun X := (R*X).trace • (1 : Mat n)
  map_add' X Y := by rw [Matrix.mul_add,trace_add,add_smul]
  map_smul' c X := by rw [Matrix.mul_smul,trace_smul,smul_eq_mul,mul_smul]; rfl

theorem correction_apply (R X : Mat n) :
    correction R X = (R*X).trace • (1 : Mat n) := rfl

theorem correction_single (R : Mat n) (i j : n) :
    correction R (Matrix.single i j 1) = R j i • (1 : Mat n) := by
  simp [correction_apply,trace_mul_single]

theorem correction_choi (R : Mat n) :
    choi (correction R) = Rᵀ ⊗ₖ (1 : Mat n) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [choi,correction_single,kroneckerMap,smul_eq_mul]

theorem scalar_trace [Nonempty n] (hp : Preserves Ψ) (he : ∀ X, Scalar (Ψ X)) :
    ∃ R : Mat n, R.IsHermitian ∧ Ψ = correction R := by
  let x := Classical.arbitrary n
  let Y (i j : n) := Ψ (Matrix.single i j 1)
  let R := Matrix.of fun i j => Y j i x x
  refine ⟨R,?_,?_⟩
  · show Rᴴ = R
    ext i j
    change star (Ψ (Matrix.single i j 1) x x) = Ψ (Matrix.single j i 1) x x
    rw [← Matrix.conjTranspose_apply,← hp.star,conjTranspose_single,star_one]
  apply on_units
  intro i j
  obtain ⟨z,hz⟩ := he (Matrix.single i j 1)
  rw [correction_single]
  change Ψ _ = Ψ (Matrix.single i j 1) x x • (1 : Mat n)
  simp [hz]

omit [Fintype n] in
theorem choi_add (Φ Ψ : Operation n n) : choi (Φ+Ψ) = choi Φ + choi Ψ := rfl

omit [Fintype n] in
theorem choi_smul (c : ℂ) (Φ : Operation n n) : choi (c • Φ) = c • choi Φ := rfl

omit [Fintype n] in
theorem choi_neg (Φ : Operation n n) : choi (-Φ) = -choi Φ := rfl

theorem Full.extension [Nonempty n] (hf : Full H) (hp : Preserves Θ)
    {σ : ℂ} (hu : Θ 1 = σ • (1 : Mat n)) (ht : Transforms m H (Θ ∘ H)) :
    ∃ (Φ : Operation n n) (R : Mat n), UCP Φ ∧ R.IsHermitian ∧
      (m : ℂ) • Φ = Θ + correction R ∧ R.trace = (m : ℂ) - σ ∧
      (choi Θ + Rᵀ ⊗ₖ (1 : Mat n)).PosSemidef := by
  obtain ⟨Φ,hc,he⟩ := ht
  let Ψ := (m : ℂ) • Φ - Θ
  have hs : Preserves Ψ := by
    intro X hx
    exact ((hc.hermitian hx).smul (show IsSelfAdjoint (m : ℂ) from star_natCast _)).sub
      (hp _ hx)
  have hz : ∀ i, Scalar (Ψ (H i)) := by
    intro i
    obtain ⟨z,hz⟩ := he i
    exact ⟨z,by simp [Ψ,hz]⟩
  have hv : Ψ 1 = ((m : ℂ) - σ) • (1 : Mat n) := by simp [Ψ,hc.unit,hu,sub_smul]
  obtain ⟨R,hr,hd⟩ := scalar_trace hs (hf.scalar hz ⟨_,hv⟩)
  have hd' : (m : ℂ) • Φ = Θ + correction R := by simp [← hd,Ψ]
  refine ⟨Φ,R,hc,hr,hd',?_,?_⟩
  · rw [hd,correction_apply,Matrix.mul_one] at hv
    let x := Classical.arbitrary n
    simpa using (Matrix.ext_iff.mpr hv x x)
  rw [← correction_choi,← choi_add,← hd',choi_smul]
  exact hc.positive.smul (by exact_mod_cast Nat.zero_le m)

#print axioms scalar_trace
#print axioms Full.extension
end Queries
end Phase.Operations
