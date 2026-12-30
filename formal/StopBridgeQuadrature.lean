import StopBridgeBitAdaptive
import BlockCubature
open Filter MeasureTheory Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Phase.Certification.Integrated.Sampling
variable {Ω V W T : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] 
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {good : Ω → Prop} {f : Ω → V} {m n : ℕ}

def Exact (μ : Measure Ω) (b : Fin n → Ω) (w : Fin n → ℝ) (f : Ω → V) :=
  (∑ i, w i • f (b i)) = ∫ x, f x ∂μ

theorem quadrature [IsFiniteMeasure μ] (hg : ∀ᵐ x ∂μ, good x) (hf : Integrable f μ) :
    ∃ (n : ℕ) (b : Fin n → Ω) (w : Fin n → ℝ), (∀ i, good (b i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = μ.real Set.univ) ∧ Exact μ b w f := by
  classical
  by_cases hz : μ = 0
  · subst μ
    exact ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,by simp,by simp [Exact]⟩
  let _ : NeZero μ := ⟨hz⟩
  obtain ⟨x₀,hx₀⟩ := hg.exists
  let best := fun x => if good x then x else x₀
  have hb (x : Ω) : good (best x) := by unfold best;split <;> assumption
  have he : f =ᵐ[μ] fun x => f (best x) := by
    filter_upwards [hg] with x hx
    simp [best,hx]
  let c := μ Set.univ
  have hc : c ≠ 0 := Measure.measure_univ_ne_zero.mpr hz
  have ht : c ≠ ∞ := measure_ne_top _ _
  have hp := ENNReal.toReal_pos hc ht
  let ν := c⁻¹ • μ
  let _ : IsProbabilityMeasure ν := ⟨ENNReal.inv_mul_cancel hc ht⟩
  have hi : Integrable (fun x => f (best x)) ν :=
    (hf.congr he).smul_measure (ENNReal.inv_ne_top.mpr hc)
  obtain ⟨n,b,w,hw,hs,hi'⟩ := QuantumLearning.Block.Cubature.quadrature hi
  refine ⟨n,best ∘ b,fun i => c.toReal * w i,fun _ => hb _,
    fun i => mul_nonneg hp.le (hw i),?_,?_⟩
  · rw [← Finset.mul_sum,hs,mul_one]
    rfl
  · simp only [Exact,Function.comp_apply,mul_smul,← Finset.smul_sum,hi',ν,
      integral_smul_measure,ENNReal.toReal_inv,smul_inv_smul₀ hp.ne']
    exact integral_congr_ae he.symm

#print axioms quadrature
end Phase.Certification.Integrated.Sampling
