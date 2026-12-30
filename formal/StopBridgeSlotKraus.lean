import StopBridgeCoherentMean
import StopBridgeReusable
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

def applyK (P : ι → Matrix B A ℂ) : Operation A B where
  toFun := channelMap P
  map_add' X Y := by simp [channelMap,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' z X := by simp [channelMap,Finset.smul_sum]

def amplitudeMatrix (P : ι → Matrix B A ℂ) : Matrix (A × B) ι ℂ :=
  Matrix.of fun z i => P i z.2 z.1

omit [DecidableEq ι] [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem applyK_eval (P : ι → Matrix B A ℂ) (X : Mat A) :
    applyK P X = ∑ i, P i * X * (P i)ᴴ := rfl

omit [DecidableEq ι] [DecidableEq B] [Fintype B] in
theorem applyK_choi (P : ι → Matrix B A ℂ) :
    choi (applyK P) = amplitudeMatrix P * (amplitudeMatrix P)ᴴ := by
  ext i j
  simp [choi,applyK_eval,Matrix.sum_apply,amplitudeMatrix,Matrix.mul_apply,Matrix.single_apply,
    ite_and]

omit [DecidableEq ι] [DecidableEq B] [Fintype B] in
theorem applyK_positive (P : ι → Matrix B A ℂ) :
    (choi (applyK P)).PosSemidef := by
  rw [applyK_choi]
  exact posSemidef_self_mul_conjTranspose _

theorem kraus {F : Operation A B} (h : (choi F).PosSemidef) :
    ∃ P : A × B → Matrix B A ℂ, F = applyK P := by
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp h.nonneg
  rw [Matrix.star_eq_conjTranspose] at hM
  let P := fun i : A × B => Matrix.of fun b a => M (a,b) i
  refine ⟨P,choi_injective ?_⟩
  rw [applyK_choi,hM]
  rfl

#print axioms applyK_choi
#print axioms applyK_positive
#print axioms kraus
end Phase.Radius.Slot
