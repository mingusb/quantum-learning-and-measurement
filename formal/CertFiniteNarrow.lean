import CertFiniteQuarter

/-!
# A dimension-one compression drawn from two independent phase columns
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

abbrev Samples (D : Type) := (Draw D × Draw D) × Colour

theorem narrow [Nonempty D] [Nonempty J] [Subsingleton J]
    (hd : Fintype.card J ≤ Fintype.card D) :
    ∃ V : Samples D → Matrix D J ℂ, (∀ s, (V s)ᴴ*V s = 1) ∧
    ∀ A : Mat D, Often (4/169) (fun s =>
      dim J / (6*dim D) * ‖A‖ ≤ ‖(V s)ᴴ*A*V s‖) := by
  obtain ⟨F,h,g⟩ := flat_columns hd
  choose V hv he using fun s : Samples D =>
    ray_unit (frame F s.1.1) (blend (frame F s.1.1) (frame F s.1.2) s.2) (frame_gram g _)
  refine ⟨V,hv, fun A => ?_⟩
  rw [show (4/169:ℝ) = (16/169)*(1/4) by norm_num]
  refine (two_sides h A).join (by norm_num) fun s hs => ?_
  refine (phase_winner (frame_gram g s.1) (frame_gram g s.2)
    (fun j => V (s,j)) (fun j => he (s,j)) A).mono fun j hj => ?_
  refine le_trans ?_ hj
  exact (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2))

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.narrow

