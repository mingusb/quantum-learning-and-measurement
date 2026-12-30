import ResetBridgeOutputEffects

/-!
# A terminal measurement depending on an earlier fresh block record
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


namespace Output
variable {ζ α β : Type} [Fintype ζ] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
lemma sum_left (U : ι → Mat α) (V : Mat β) :
    (∑ i, U i) ⊗ₖ V = ∑ i, U i ⊗ₖ V := by
  ext
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
lemma sum_right (U : Mat α) (V : ι → Mat β) :
    U ⊗ₖ (∑ i, V i) = ∑ i, U ⊗ₖ V i := by
  ext
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]

omit [DecidableEq α] [DecidableEq β] in
lemma product_rp (U X : Mat α) {H Y : Mat β} (hh : H.PosSemidef) (hy : Y.PosSemidef) :
    rp (U ⊗ₖ H) (X ⊗ₖ Y) = rp U X * rp H Y := by
  rw [rp,← Matrix.mul_kronecker_mul,trace_kronecker,Complex.mul_re,
    trace_im_zero hh.isHermitian hy.isHermitian,mul_zero,sub_zero]
  rfl

def combine (K : ζ → (Σ _ : ι, Ω) → Mat α) (H : ι → Mat β) (z : ζ) (y : Ω) :=
  ∑ i, K z ⟨i,y⟩ ⊗ₖ H i

variable {K : ζ → (Σ _ : ι, Ω) → Mat α} {H : ι → Mat β}

omit [Fintype Ω] [Fintype α] [Fintype β] in
theorem combined (hk : ∀ p, POVM (fun z => K z p)) (hh : POVM H) (y : Ω) :
    POVM (fun z => combine K H z y) := by
  refine ⟨fun z => posSemidef_sum _ (fun i _ =>
    ((hk ⟨i,y⟩).positive z).kronecker (hh.positive i)),?_⟩
  simp only [combine]
  rw [Finset.sum_comm]
  simp only [← sum_left,fun p => (hk p).total,← sum_right,hh.total,one_kronecker_one]

omit [Fintype ζ] [DecidableEq α] in
theorem combined_read (hh : POVM H) {Y : Mat β} (hy : Y.PosSemidef) (X : Mat α)
    (z : ζ) (K : ζ → (Σ _ : ι, Ω) → Mat α) (p : Ω → ℝ) :
    (∑ y, rp (combine K H z y) (X ⊗ₖ Y) * p y) =
    ∑ q : Σ _ : ι, Ω, rp (K z q) X * (rp (H q.1) Y * p q.2) := by
  rw [Fintype.sum_sigma,Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [combine,rp_comm,rp_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [rp_comm,product_rp _ _ (hh.positive i) hy,mul_assoc]

end Output

end Precision
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Precision.Output.combined
#print axioms QuantumLearning.Reset.Precision.Output.combined_read
