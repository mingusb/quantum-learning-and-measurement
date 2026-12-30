import PaperAuditPooledState

/-!
# Purified instrument outcomes and arbitrary conditional replacements
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {n : ℕ} {M L J : Type} [Fintype M] [Fintype L] [Fintype J]

/-- Right multiplication of rows. The matrices are transposes of
the usual column-vector instrument maps. The output dimensions can
vary with the recorded outcome. -/
def Instrument [DecidableEq M] {U : J → Type} [∀ j, Fintype (U j)]
    (V : ∀ j, Matrix M (U j) ℂ) : Prop :=
  ∑ j, V j * (V j)ᴴ = 1

lemma split_gram [DecidableEq M] {U : J → Type} [∀ j, Fintype (U j)]
    (ψ : State n M) (V : ∀ j, Matrix M (U j) ℂ) (h : Instrument V) :
    ∑ j, gram (ψ * V j) = gram ψ := by
  have he (j : J) : gram (ψ * V j) = ψ * (V j * (V j)ᴴ) * ψᴴ := by
    simp only [gram,conjTranspose_mul,Matrix.mul_assoc]
  unfold Instrument at h
  simp_rw [he]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,h,Matrix.mul_one]
  rfl

def replace (i : Fin n) (ψ : State n M) (W : Label → Matrix M L ℂ) : State n L :=
  Matrix.of fun x j => (ψ * W (x i)) x j

lemma label_only [DecidableEq M] (i : Fin n) (ψ : State n M) (W : Label → Matrix M L ℂ)
    (hw : ∀ g, W g * (W g)ᴴ = 1) :
    Same i (gram ψ) (gram (replace i ψ W)) := by
  intro x y hxy
  have he : gram (ψ * W (x i)) = gram ψ := by
    rw [gram,gram,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc ψ,hw,Matrix.mul_one]
  rw [← he]
  simp only [gram,Matrix.mul_apply,conjTranspose_apply,replace,of_apply,hxy]

#print axioms split_gram
#print axioms label_only
end QuantumLearning.GateTetra.Pooled
