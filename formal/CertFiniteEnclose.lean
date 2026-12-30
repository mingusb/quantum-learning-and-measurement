import CertFiniteBasis

/-!
# Comparing two-sided compression with compression to one larger plane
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

variable {G : Matrix D T ℂ} {V : Matrix D J ℂ}

omit [DecidableEq D] in
theorem fixes_plane (hv : Vᴴ*V=1) (hf : ∀ x, ∃ y, act V y = act F x) : V * (Vᴴ * F) = F := by
  apply Matrix.toEuclideanLin.injective
  ext x : 1
  change act (V * (Vᴴ * F)) x = act F x
  obtain ⟨y,hy⟩ := hf x
  rw [act_mul,act_mul,← hy,← act_mul Vᴴ V,hv]
  simp [act]

omit [DecidableEq D] in
theorem inside (hf : Fᴴ*F=1) (hg : Gᴴ*G=1)
    (he : V * (Vᴴ * F) = F) (he' : V * (Vᴴ * G) = G) (A : Mat D) :
    ‖Fᴴ*A*G‖ ≤ ‖Vᴴ*A*V‖ := by
  have l : ‖(Vᴴ * F)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact channel_iso_norm (by rw [conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,he,hf])
  have r : ‖Vᴴ * G‖ ≤ 1 := channel_iso_norm (by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,he',hg])
  have eq : (Vᴴ*F)ᴴ * (Vᴴ*A*V) * (Vᴴ*G) = Fᴴ*A*G := by
    rw [← Matrix.mul_assoc (Vᴴ*F)ᴴ,← Matrix.mul_assoc (Vᴴ*F)ᴴ,← conjTranspose_mul,he,Matrix.mul_assoc,he']
  rw [← eq]
  exact le_trans (Matrix.l2_opNorm_mul _ _)
    ((mul_le_of_le_one_right (norm_nonneg _) r).trans
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) l)))

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.fixes_plane
#print axioms Phase.Certification.Finite.inside

