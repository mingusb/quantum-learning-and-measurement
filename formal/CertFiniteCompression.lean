import CertFiniteNarrow

/-!
# An explicit finite random compression in all positive dimensions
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

theorem compression [Nonempty J] (hd : Fintype.card J ≤ Fintype.card D) :
    ∃ V : Samples D → Matrix D J ℂ, (∀ s, (V s)ᴴ*V s = 1) ∧
    ∀ A : Mat D, Often (4/169) (fun s =>
      dim J / (9*dim D) * ‖A‖ ≤ ‖(V s)ᴴ*A*V s‖) := by
  let : Nonempty D := Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le hd)
  rcases le_or_gt (Fintype.card J) 1 with h|h
  · let : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp h
    obtain ⟨V,hv,he⟩ := narrow hd
    refine ⟨V,hv,fun A => (he A).mono fun s hs => ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (dim_pos (n := J)).le (by have := dim_pos (n := D); positivity)
        (by linarith only [dim_pos (n := D)])) (norm_nonneg _)) hs
  · obtain ⟨V,hv,he⟩ := wide h hd
    refine ⟨fun s => V s.1,fun s => hv s.1,fun A => ?_⟩
    rw [show (4/169:ℝ) = 4/169*1 by ring]
    refine ((he A).lower (by norm_num : (4/169:ℝ) ≤ 16/169)).join zero_le_one ?_
    exact fun _ hs => certain fun _ => hs

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.compression

