import PaperAuditSeveralSpanning

/-!
# A simultaneous comparison in every direction of the parameter space
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E}

abbrev dimension (K : Set E) := Module.finrank ℝ (Submodule.span ℝ K)

theorem covering (hc : IsCompact K) (hp : 0 < dimension K) :
    ∃ z : Fin (1000 * dimension K) → E, (∀ i, z i ∈ K) ∧
      ∀ g ∈ K, ∀ L : E →L[ℝ] ℝ, 999 * (L g)^2 ≤ ∑ i, (L (z i))^2 := by
  let V := Submodule.span ℝ K
  let b := Module.finBasis ℝ V
  let w := b.equivFun
  have hs := separates (K := K) w
  have hk := (restricted hc).image (show Continuous w from w.toLinearMap.continuous_of_finiteDimensional)
  have : Nonempty (Fin (dimension K)) := ⟨⟨0,hp⟩⟩
  obtain ⟨u,hu,ht⟩ := uniform_rows (κ := Fin (1000 * dimension K)) hk hs (by simp [dimension,V])
  choose z hz he using hu
  refine ⟨fun i => z i,hz,?_⟩
  intro g hg L
  let H := fun i => L (b i).val
  have hm (x : V) : w x ⬝ᵥ H = L x.val := by
    have hy := congrArg (fun t : V => L t.val) (b.equivFun_symm_apply (w x))
    rw [show b.equivFun.symm (w x) = x from w.symm_apply_apply x] at hy
    simpa only [dotProduct,H,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,
      smul_eq_mul] using hy.symm
  let y : V := ⟨g,Submodule.subset_span hg⟩
  have hv := ht (w y) ⟨y,hg,rfl⟩ H
  simpa only [← he,hm,y] using hv

#print axioms covering
end QuantumLearning.Several.Fisher
