import CertFinitePlane

/-!
# Realizing a prescribed plane by an isometric matrix
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)

theorem gram_of_map (e : Ket J →ₗᵢ[ℂ] Ket D) (V : Matrix D J ℂ)
    (he : ∀ x, act V x = e x) :
    Vᴴ * V = 1 := by
  apply Matrix.toEuclideanLin.injective
  ext x : 1
  change act (Vᴴ*V) x = act 1 x
  rw [act_mul,show act 1 x = x by simp [act]]
  apply ext_inner_left ℂ
  intro y
  change ⟪y, Matrix.toEuclideanLin Vᴴ (act V x)⟫_ℂ = _
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_right]
  change ⟪act V y,act V x⟫_ℂ = _
  rw [he,he,e.inner_map_map]

theorem realize_plane (P : Submodule ℂ (Ket D)) (h : finrank ℂ P = Fintype.card J) :
    ∃ V : Matrix D J ℂ, Vᴴ*V=1 ∧ ∀ x ∈ P, ∃ y, act V y = x := by
  let b := (stdOrthonormalBasis ℂ P).reindex
    (Fintype.equivOfCardEq (show Fintype.card (Fin (finrank ℂ P)) = Fintype.card J by
      rw [Fintype.card_fin,h]))
  let e : Ket J →ₗᵢ[ℂ] Ket D := P.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let V : Matrix D J ℂ := Matrix.toEuclideanLin.symm e.toLinearMap
  have he (x : Ket J) : act V x = e x := by
    change (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm e.toLinearMap)) x = e x
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨V, gram_of_map e V he, fun x hx => ⟨b.repr ⟨x,hx⟩,?_⟩⟩
  rw [he]
  change (b.repr.symm (b.repr ⟨x,hx⟩) : P).val = x
  rw [LinearIsometryEquiv.symm_apply_apply]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.gram_of_map
#print axioms Phase.Certification.Finite.realize_plane

