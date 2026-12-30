import OrderControlled

/-!
# Two orders reproduce the whole finite law for three independently set phase channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


open Metrology
variable {Ω : Type} [Fintype Ω]

theorem sum_mirror (E : Ω → CM) :
    ∑ i, mirror (E i) = mirror (∑ i, E i) := by
  ext i j
  simp only [mirror,reflect,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.submatrix_apply,Matrix.transpose_apply,Finset.smul_sum,← Finset.sum_add_distrib]

theorem two_simulation {E : Ω → CM} (he : Realizes E jointRaw) :
    Circuit TwoOrders (fun i => mirror (E i)) := by
  have hn : Normal (∑ i, E i) := he.2
  have h : Normal (mirror (∑ i, E i)) := by
    apply (normal_iff _).mpr
    intro x y z hx hy hz
    rw [eval_mirror]
    exact (normal_iff _).mp hn x y z hx hy hz
  have hp := Matrix.posSemidef_sum Finset.univ (fun i _ => he.1 i)
  obtain ⟨B,hb,g⟩ := make_two (mirror_psd hp) h (mirror_symm _)
  have := normalized_nonempty hn
  rw [← sum_mirror] at g
  obtain ⟨M,hM,hm⟩ := realize_split (fun i => mirror_psd (he.1 i)) g
  exact ⟨B,M,hb,hM,hm⟩

theorem heterogeneous (H : Ω → Mat (Ix × Ix)) (p : ∀ i, (H i).PosSemidef)
    (n : ∀ x y z : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
      ((∑ i, H i)*ordinary (state3 x y z)).trace = 1) :
    ∃ B M, TwoOrders B ∧ Observable M ∧ ∀ i (x y z : ℂ),
      (M i * (B * state3 x y z * Bᴴ)).trace = (H i * ordinary (state3 x y z)).trace := by
  obtain ⟨B,M,c,h,e⟩ := full_output (two_simulation (compressed_three H p n))
  refine ⟨B,M,c,h,fun i x y z => ?_⟩
  rw [e,eval_mirror,cut_law,eval3]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.sum_mirror
#print axioms Phase.ThreeCalls.two_simulation
#print axioms Phase.ThreeCalls.heterogeneous

