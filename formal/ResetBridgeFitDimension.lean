import ResetBridgeFitStateOnly
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}

variable {p j : ℕ} {u : ℝ}


omit [Nonempty n] in
theorem process_span (V : Submodule ℝ (Mat n)) :
    vectorSpan ℝ {X | proc V X} = space V := by
  let S := {X | proc V X}
  have hs : 1 ∈ S := proc_one V
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨X,hX,rfl⟩
    exact difference hX (proc_one V)
  intro D hd
  by_cases h : D = 0
  · rw [h]
    exact Submodule.zero_mem _
  have he := norm_pos_iff.mpr h
  have hpos := IsSelfAdjoint.neg_algebraMap_norm_le_self D hd.2
  rw [Algebra.algebraMap_eq_smul_one,Matrix.le_iff,sub_neg_eq_add] at hpos
  have hp := hpos.smul (inv_nonneg.mpr he.le)
  rw [smul_add, inv_smul_smul₀ he.ne'] at hp
  have hx : ‖D‖⁻¹ • D + 1 ∈ S := ⟨hp,by rw [add_sub_cancel_right];exact V.smul_mem _ hd.1⟩
  have hh := vsub_mem_vectorSpan ℝ hx hs
  rw [vsub_eq_sub,add_sub_cancel_right] at hh
  have hD := (vectorSpan ℝ S).smul_mem ‖D‖ hh
  rw [smul_inv_smul₀ he.ne'] at hD
  exact hD

omit [Nonempty n] in
theorem affine_dimension (V : Submodule ℝ (Mat n)) :
    Module.finrank ℝ (vectorSpan ℝ {X | proc V X}) = dim V := by
  rw [process_span,dim]

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.affine_dimension
