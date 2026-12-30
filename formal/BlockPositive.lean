import BlockChannel
import BlockRegisters

/-!
# Positive linear maps for the concrete network representation

These constructions act on the full input matrix, including matrices that are
entangled across different specimens. They will yield positive tester effects
without assuming positivity of an abstract tester.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Registers

variable {M N T G : Type*} [Fintype M] [Fintype G]

def sandwich (K : Matrix N M ℂ) : Mat M →ₚ[ℂ] Mat N :=
  PositiveLinearMap.mk₀
    { toFun := fun X => K * X * Kᴴ
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    fun _ hx => ((Matrix.nonneg_iff_posSemidef.mp hx).mul_mul_conjTranspose_same K).nonneg

def scaleSandwich (c : ℂ) (hc : 0 ≤ c) (K : Matrix N M ℂ) : Mat M →ₚ[ℂ] Mat N :=
  PositiveLinearMap.mk₀
    { toFun := fun X => c • (K * X * Kᴴ)
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul, smul_add]
      map_smul' := fun _ _ => by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm, RingHom.id_apply] }
    fun _ hx => (((Matrix.nonneg_iff_posSemidef.mp hx).mul_mul_conjTranspose_same K).smul hc).nonneg

def prepare (T : Type*) {ρ : Mat M} (hρ : 0 ≤ ρ) : Mat T →ₚ[ℂ] Mat (T × M) :=
  PositiveLinearMap.mk₀
    { toFun := fun X => X ⊗ₖ ρ
      map_add' := fun _ _ => by rw [Matrix.add_kronecker]
      map_smul' := fun _ _ => by rw [Matrix.smul_kronecker, RingHom.id_apply] }
    fun _ hx => ((Matrix.nonneg_iff_posSemidef.mp hx).kronecker
      (Matrix.nonneg_iff_posSemidef.mp hρ)).nonneg

def restrict (f : N → M) : Mat M →ₚ[ℂ] Mat N :=
  PositiveLinearMap.mk₀
    { toFun := fun X => X.submatrix f f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    fun _ hx => ((Matrix.nonneg_iff_posSemidef.mp hx).submatrix f).nonneg

theorem trace_positive [DecidableEq M] {E X : Mat M} (he : 0 ≤ E) (hx : 0 ≤ X) :
    0 ≤ Matrix.trace (E * X) := by
  obtain ⟨K, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he
  have h₀ := ((Matrix.nonneg_iff_posSemidef.mp hx).mul_mul_conjTranspose_same K).trace_nonneg
  rwa [trace_mul_cycle] at h₀

def outcome [DecidableEq M] {E : Mat M} (he : 0 ≤ E) : Mat M →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun X => Matrix.trace (E * X)
      map_add' := fun _ _ => by rw [Matrix.mul_add, trace_add]
      map_smul' := fun _ _ => by rw [Matrix.mul_smul, trace_smul, RingHom.id_apply] }
    fun _ hx => trace_positive he hx

def act (T : Type*) [Fintype T] [DecidableEq T] (K : G → Matrix N M ℂ) :
    Mat (T × M) →ₚ[ℂ] Mat (T × N) :=
  ∑ g, sandwich ((1 : Mat T) ⊗ₖ K g)

variable [Fintype T] [DecidableEq T]

theorem act_tensor (K : G → Matrix N M ℂ) (X : Mat T) (ρ : Mat M) :
    act T K (X ⊗ₖ ρ) = X ⊗ₖ Last.instrument K ρ := by
  simp [act]
  change ∑ g, ((1 : Mat T) ⊗ₖ K g) * (X ⊗ₖ ρ) * ((1 : Mat T) ⊗ₖ K g)ᴴ = _
  simp only [← Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Last.instrument, Finset.mul_sum]

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

/-- The positive map from all Choi registers to the active labels and memory.
The inputs x need not be deterministic, positive, or equal to one another. -/
def Carries (s : Finset I) (ρ : (I → Mat D) → Mat M) : Prop :=
  ∃ Φ : Mat (I → D) →ₚ[ℂ] Mat ((I → D) × M),
    ∀ x, Φ (tensor univ x) = tensor s x ⊗ₖ ρ x

omit [Fintype M] [DecidableEq I] [Fintype D] [DecidableEq D] in
theorem initial {ρ : Mat M} (hρ : 0 ≤ ρ) :
    Carries (D := D) (univ : Finset I) (fun _ => ρ) :=
  ⟨prepare _ hρ, fun _ => rfl⟩

theorem Carries.instrument {s : Finset I} {ρ : (I → Mat D) → Mat M}
    (h : Carries s ρ) (K : G → Matrix N M ℂ) :
    Carries s (fun x => Last.instrument K (ρ x)) := by
  obtain ⟨Φ, hΦ⟩ := h
  refine ⟨(act (I → D) K).comp Φ, fun x => ?_⟩
  change act _ K (Φ (tensor univ x)) = _
  rw [hΦ, act_tensor]

omit [Fintype D] [DecidableEq D] [DecidableEq I] in
theorem Carries.finish [DecidableEq M] [Nonempty D] {ρ : (I → Mat D) → Mat M}
    (h : Carries ∅ ρ) {E : Mat M} (he : 0 ≤ E) :
    ∃ f : Mat (I → D) →ₚ[ℂ] ℂ, ∀ x, f (tensor univ x) = Matrix.trace (E * ρ x) := by
  obtain ⟨Φ, hΦ⟩ := h
  let a : I → D := fun _ => Classical.arbitrary D
  let j : M → (I → D) × M := fun m => (a, m)
  refine ⟨(outcome he).comp ((restrict j).comp Φ), fun x => ?_⟩
  change Matrix.trace (E * (Φ (tensor univ x)).submatrix j j) = _
  rw [hΦ]
  have hsub : (tensor ∅ x ⊗ₖ ρ x).submatrix j j = ρ x := by
    ext
    simp [j, kroneckerMap_apply, tensor_apply]
  rw [hsub]

end Registers

#print axioms Registers.Carries.instrument
#print axioms Registers.Carries.finish

end QuantumLearning.Block

