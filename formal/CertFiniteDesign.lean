import CertFiniteMixture

/-!
# Explicit weighted two-design in each finite dimension
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] [DecidableEq D]

theorem design [Nonempty D] : TwoDesign (prob (D := D)) direction := by
  refine ⟨prob_nonneg,prob_total,?_,mixture⟩
  rintro (i | x)
  · exact basis_unit i
  · exact flat_unit x

theorem design_exists (hd : 2 ≤ Fintype.card D) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (v : Fin m → Col D), TwoDesign p v := by
  let : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  let e := (Fintype.equivFin (D ⊕ Draw D)).symm
  refine ⟨_,fun i => prob (e i),fun i => direction (e i),
    fun i => prob_nonneg (e i),(Equiv.sum_comp e prob).trans prob_total,
    fun i => (design (D := D)).unit (e i),?_⟩
  intro i j k l
  exact (Equiv.sum_comp e (fun x => (prob x : ℂ) * (project (direction x) i j *
    project (direction x) k l))).trans (mixture i j k l)

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.design
#print axioms Phase.Certification.Finite.design_exists

