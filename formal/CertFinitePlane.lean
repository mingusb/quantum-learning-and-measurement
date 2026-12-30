import CertFiniteTwo

/-!
# A common plane for two frames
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

omit [DecidableEq D] in
theorem pad_plane (S : Submodule ℂ (Ket D)) {n : ℕ}
    (hn : finrank ℂ S ≤ n) (hn' : n ≤ Fintype.card D) :
    ∃ P : Submodule ℂ (Ket D), S ≤ P ∧ finrank ℂ P = n := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨S,le_rfl,rfl⟩
  | succ n _ ih =>
    obtain ⟨P,hP,he⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := P.exists_of_finrank_lt (by rw [he,finrank_euclideanSpace]; omega)
    have h : v ∉ P := by simpa using hv 1 one_ne_zero
    exact ⟨P ⊔ Submodule.span ℂ {v}, hP.trans le_sup_left,
      (Submodule.finrank_sup_span_singleton h).trans (by rw [he])⟩

omit [DecidableEq D] in
theorem shared_plane (F G : Matrix D T ℂ) {n : ℕ} (hn : 2*Fintype.card T ≤ n)
    (hn' : n ≤ Fintype.card D) :
    ∃ P : Submodule ℂ (Ket D), finrank ℂ P = n ∧
      (∀ x, act F x ∈ P) ∧ (∀ x, act G x ∈ P) := by
  let S := LinearMap.range (Matrix.toEuclideanLin F)
  let R := LinearMap.range (Matrix.toEuclideanLin G)
  have hs : finrank ℂ S ≤ Fintype.card T := by
    rw [← finrank_euclideanSpace (𝕜 := ℂ)]
    exact LinearMap.finrank_range_le _
  have hr : finrank ℂ R ≤ Fintype.card T := by
    rw [← finrank_euclideanSpace (𝕜 := ℂ)]
    exact LinearMap.finrank_range_le _
  have hi := Submodule.finrank_sup_add_finrank_inf_eq S R
  obtain ⟨P,hP,he⟩ := pad_plane (S ⊔ R) (by omega : finrank ℂ ↥(S ⊔ R) ≤ n) hn'
  exact ⟨P,he,fun x => hP (Submodule.mem_sup_left (show act F x ∈ S from ⟨x,rfl⟩)),
    fun x => hP (Submodule.mem_sup_right (show act G x ∈ R from ⟨x,rfl⟩))⟩

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.pad_plane
#print axioms Phase.Certification.Finite.shared_plane

